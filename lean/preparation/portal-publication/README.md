# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Equatorial multiplicativity of the qubit Wigner distance (Dutta–Tushar, Conjecture 5.6)

## Original statement

    For every pair of equatorial single-qubit density matrices $\rho$ and $\sigma$ in the fixed Wootters product frame, does the Wigner distance satisfy
    $$
    C(\rho\otimes\sigma)=C(\rho)+C(\sigma)+C(\rho)C(\sigma)?
    $$

## Source or original work

    Dutta and Tushar, A Phase-Space Geometric Measure of Magic in Qubit Systems, arXiv:2603.20792v3, §5.4, p. 8, Conjecture 5.6.

## Definitions and assumptions

    The matrices $\rho,\sigma\in M_2(\mathbb{C})$ are positive semidefinite and have trace one. Equatorial means $\operatorname{Tr}(\rho Z)=\operatorname{Tr}(\sigma Z)=0$, where $Z$ is the Pauli $Z$ matrix. This includes mixed states and states on the equator with $C=0$.
    
    For $q,p\in\mathbb{F}_2$, use $A_{q,p}=\tfrac12(I+(-1)^pX+(-1)^{q+p}Y+(-1)^qZ)$, where $X,Y,Z$ are the Pauli matrices. For $n=1,2$ and $\alpha=(\alpha_1,\ldots,\alpha_n)$, set $A_\alpha=A_{\alpha_1}\otimes\cdots\otimes A_{\alpha_n}$ and $W_\tau(\alpha)=2^{-n}\operatorname{Tr}(\tau A_\alpha)$. The Wigner distance is
    $$
    C(\tau)=\min_{w\in\operatorname{conv}\{W_\omega:\ \omega\in\mathrm{Stab}_n\}}\|W_\tau-w\|_1,\qquad
    \|u\|_1=\sum_\alpha |u(\alpha)|.
    $$
    Here $\mathrm{Stab}_n$ consists of the pure stabilizer density matrices. A stabilizer vector spans the common $+1$ eigenspace of an abelian subgroup of order $2^n$ in the $n$-qubit Pauli group. On the left side of the conjecture, the convex hull includes all two-qubit pure stabilizer Wigner functions, including those of entangled stabilizer states.
