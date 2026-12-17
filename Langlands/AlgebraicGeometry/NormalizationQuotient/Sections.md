# Sections of the quotient over a chart containing its support

`projective_sections` works on affine opens $U\subseteq S$ and
$V\subseteq y^{-1}U$ whose inverse images on the scheme-theoretic support
of the normalization quotient agree. Let $R,A,B$ be the coordinate rings
of $U,V,\xi^{-1}V$ respectively, and put $M=\Gamma(V,Q)$ for the quotient
sheaf $Q$. All scalar structures come from the indicated maps on sections.

The annihilator of $M$ is the ideal of the support on $V$. The restriction
from $A$ to the ring of the support over $V$ is surjective with this kernel.
Since that part of the support is exactly the preimage of $U$ and the support
is finite over $S$, the quotient of $A$ by this ideal is finite over $R$.
This is the content of `finite_support_algebra` with the support ideal sheaf.

`Stacks.Algebraization.affine_sections_cokernel_exact` and surjectivity
on affine sections of an epimorphism of quasi-coherent modules give the
exact sequence $A\to B\to M\to 0$. Properness of $y$ gives finite type for
$A$ over $R$. Finiteness of $\xi$ gives finiteness of $B$ over $A$.
Smoothness of $Z\to S$ gives finite presentation of $B$ as an $R$-algebra
and flatness as an $R$-module. The finite presentation lemma of
[Algebra](Algebra.md) now applies to $M$. The results of [Fibres](Fibres.md)
give injectivity after tensoring $A\to B$ with any field over $R$. The
projectivity criterion of [Algebra](Algebra.md) proves that $M$ is finite
projective over $R$.
