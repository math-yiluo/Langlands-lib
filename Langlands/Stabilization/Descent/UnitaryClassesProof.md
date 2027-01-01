# The normalized descent pair of the unitary identity

`PrenormParameters.unitaryClasses` proves
[`UnitaryClassesStatement`](UnitaryClasses.md) for any realization in the
sense of [`Diagonal.realizes`](UnitaryAction.md). Put
$a=J.\mathrm{point}(\mathrm{unitaryPoint}(C))$ and $q=K.\mathrm{pair}(p.\mathrm{val})$.

By [`J.point_val`](ParameterClasses.md), the value of $a$ is $1$.
Applying `J.ordinary` to the class of `unitaryPoint C` and then
`J.classes_mk` identifies the image of its ordinary parameter under
`K.phi` with `J.chiDesc (orbitClass a)`. The readout in the realization
lets `J.compute` identify this same label with `q.classOf`. Since $p$ is
positive by its subtype condition, [`H.normalized`](ParameterChambers.md)
gives normalization of $q$. Together these facts put $q$ in the stated
[normalized fibre](ChamberParameters.md).

By [`K.mu`](ParameterPairs.md) and the realization, the torus coordinate
of $q$ is `E.mu`, defined as the inverse image of $(-1,1)$ under `E.ab`.
For each $\sigma$, `K.omega` identifies the underlying automorphism of
$q.\mathrm{omega}(\sigma)$ with that of $p$. The [model's Weyl action](ParameterCoordinates.md)
is evaluation of this automorphism. Thus a single substitution gives both
the formula on the entire torus (swap the products on the outer coset,
fix them otherwise) and the lift carrying the prescribed Weyl element.
The same lift retains its basedness and connected-centralizer condition.

Finally, injectivity of `J.chiDesc` reduces the label test for $b$ to
`orbitClass b = orbitClass a`. By
[`TwistedElliptic.stableConjugacy`](../TwistedElliptic/StableConjugacyProof.md),
stable conjugacy is an equivalence relation. If the orbits agree, $b$
belongs to the orbit of $a$ by reflexivity at $b$. Conversely, stable
conjugacy from $a$ to $b$ gives inclusion of the orbit of $b$ in that of
$a$ by transitivity. Symmetry gives the reverse inclusion. This test
identifies the stable orbit of $1$ among all rational semisimple points.
