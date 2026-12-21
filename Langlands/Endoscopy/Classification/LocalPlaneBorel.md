# A distinct constituent of the GL₂ Borel term

For the degree-two standard representation in AGIKMS §5.4 one can
identify the last quotient of the GL cut complex from the composition
factors of a single normalized induction. This is a consequence of
the signed class formula for that complex.

For a complex with input $A$, `GLComplex.BorelConstituent` says that
$Z$ is irreducible, is inequivalent to $A$, and occurs as a subquotient
of the normalized induction $M$ of the normalized Jacquet module of $A$
along the complete flag.

`GLComplex.borel_last` assumes degree two, an irreducible input and a
support shape with $b$ blocks. It proves $b=2$ and gives existence of an
isomorphism from the last quotient to $Z$ for every such constituent.
Indeed, there are precisely two shapes, indexed by the empty and full
cut sets. The empty cut contributes the identity functor on classes.
Hence `GLComplex.signed_class` gives the class of the last quotient as
$$
(-1)^{2-b}(-[A]+[M]).
$$
The coefficient of $Z$ in $[A]$ vanishes, while its coefficient in $[M]$
is positive by the exact constituent multiplicity criterion. Since the
last quotient is irreducible, its coefficient is zero or one. This rules
out $b=1$, and for $b=2$ the coefficient must be one, giving the
isomorphism.

`GLComparison.OtherBorel` takes $Z$ to be the target standard model
pulled back along the given GL chart. `GLComparison.detects_borel` uses
the resulting isomorphism as a nonzero intertwiner in
`GLComparison.detects_plane`. With `PlaneExtensions` it therefore
detects the sign $-1$.
