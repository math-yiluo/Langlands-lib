# Dilation of adjoint invariants

This module proves the scaling law used for the split slice in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §1.2, p. 9. It derives the law from injectivity on invariants and homogeneity on the torus.

Put $R=k[\mathfrak g]$. The element `dilation P` of $R[t]$ is the evaluation of $P$ on $t$ times the universal vector extended to $R[t]$. By naturality of `Lie.evaluation`, applying the coefficient map corresponding to an $A$-valued vector $x$ gives $P(tx)$ in $A[t]$. Scalar multiplication commutes with the adjoint action, so for invariant $P$ this polynomial has the same value for $x$ and every adjoint translate. Comparing coefficients proves that each coefficient of `dilation P` belongs to `adjointInvariants G`.

Suppose evaluation on the universal linear combination of the toral directions is injective on invariant functions. Suppose also that the resulting polynomial for $P$ is homogeneous of degree $d$. Restricting the dilation to that combination gives $t^d$ times the restricted polynomial. Injectivity applied coefficient by coefficient gives the same identity in $R[t]$. Finally `invariant_scale` evaluates at an arbitrary $x$ and $z\in A$ to obtain $P(zx)=z^dP(x)$. The indeterminate makes the argument valid over finite fields as well.
