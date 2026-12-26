# Evaluating the geometric character on the absolute pushout

`geometricComparison` applies `DifferenceCoverStatement` to obtain the
stable set of difference roots, the restricted data, the character $\theta$
and the tuple calculation. It then uses the given gauge comparison twice.

Choose a bounded pair $b$ over the prescribed cocycle $t_p$. At any one
comparison isomorphism, `IsComparison` gives an ordinary cocycle $z$ such
that $b_2 z$ restricts to the specified finite cochain. Here $b_2$ denotes
the cochain of $b$. The cocycle equation for $z$ shows that the product
still has inverse differential $t_p$. Since the torus splits over $K$,
base extension from $K$ to $E$ on cocharacters is surjective by
`cocharacterLattice.towerExtension_bijective`. Thus `restrictDual` is
injective and the product is the unique cochain with the required restriction.

Now take any comparison isomorphism $e$. The composite $\theta\circ e$ is
genuine because $e$ preserves the kernel map. Apply `IsComparison` again
with $b$. Its evaluation formula on the pseudo-universal cover gives
`HasFiniteParameter`, since the new product cochain has the same restriction
and hence agrees pointwise with the unique cochain just found.

For a geometric lift $y$ from the tuple calculation, evaluation at
$e^{-1}y$ gives the classical second factor. Pull the pinning pairing back
along $e$, preserving genuineness. The projection formula for $e$ makes
$(e^{-1}y,b_1)$ a point of the auxiliary pullback. Evaluate the auxiliary
factor there by `IsPrimeOnTorus` and use the comparison on $(b_x,b_1)$
to obtain the claimed formula. This uses no cancellation of pinning values.
