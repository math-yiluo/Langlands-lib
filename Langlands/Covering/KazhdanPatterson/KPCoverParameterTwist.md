# Determinant twists of the normalized covering parameter

Let the covering group be the extension by the group of $n$-th roots of unity
of $\mathrm{GL}_{r+1}(F)$ defined by a central cocycle. Fix a uniformizer
$\varpi$ and a complex unit $z$. The character `kpCoverUnramifiedCharacter`
pulls the unramified character taking $\varpi$ to $z$ back through the
determinant and the projection from the extension. It kills any splitting of
the integral subgroup since the determinant there is a unit.

For a compact open subgroup in the kernel and an admissible representation
with a one-dimensional fixed space, `kpCoverStandardParameter_twist` proves
that twisting multiplies each entry of the normalized covering parameter by
$z^n$. The parameter uses `KPCoverStandardTest` and the same auxiliary
$p$-adic field for the two representations. The formula does not require
irreducibility.

The computation follows from the double cosets defining the tests. The
$i$-th representative projects to the diagonal of the $n$-th power of the
standard tuple, so its determinant is $(\varpi^i)^n$. Multiplication by the
character scales the entire double coset by $(z^n)^i$ and commutes with the
half-modulus normalization. Twisting preserves the fixed space and
admissibility. The open kernel gives local constancy, so the distribution of
the twisted representation is the original distribution applied to the
weighted test. This computes all standard Hecke scalars. Their homogeneity
and joint injectivity give the parameter identity.
