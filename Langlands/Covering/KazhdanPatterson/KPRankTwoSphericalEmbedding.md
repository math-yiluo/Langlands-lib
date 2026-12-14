# Power parameters of spherical irreducibles in rank two

Take a central cocycle cover of $\mathrm{GL}_2(F)$ by $\mu_n(F)$ over a
nonarchimedean local field, with $n$ nonzero in $F$. Suppose the cocycle
on diagonal matrices is `torusPairing H 0` and the integral splitting `D`
is normalized. Write $K$ for the image of its lift.

For a genuine principal series datum $P$, `rankTwoSphericalPair` evaluates
the two coordinate power characters of `rankTwoParameter` at the
uniformizer of `LocalFieldData.ofInstances F`. This internal construction
provides the pair required by the local condition `KPOutsidePrincipalEmbedding`.
The definition can be evaluated without any sphericity condition.

If the principal series contains a nonzero $K$-fixed vector,
`rankTwoParameter_eq_sphericalPair` gives the full power characters
$\chi_i(a)=z_i^{\operatorname{ord}(a)}$ in terms of this pair. Indeed,
`kpPrincipalSeriesFixedVectorsEquiv` takes the fixed vector to a nonzero
vector in the inducing representation fixed by the intersection of the
covered torus with $K$. Its central character is consequently trivial on
the centre of the covered torus intersected with $K$. This intersection
contains the coordinate power sections of all integral units by the
diagonal normalization. Dividing $a$ by the uniformizer to the power
$\operatorname{ord}(a)$ leaves an integral unit, giving the formula.

`exists_rankTwo_spherical_embedding` applies to every irreducible smooth
genuine representation with a nonzero $K$-fixed vector. By
`rankTwo_spherical_jacquet_ne_zero` that vector has nonzero image in the
upper unipotent quotient. As the Borel is proper, the representation
cannot be quasicuspidal. Thus `exists_rankTwo_principal_embedding` gives
an embedding in a genuine normalized principal series. Its image contains
a nonzero fixed vector, so the formula above applies even if the induction
is reducible.
