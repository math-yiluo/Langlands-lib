# Simultaneous equivariance in a split semiabelian presentation

Let $k$ be algebraic over a finite field $F$, and choose a split semiabelian
presentation of a commutative group scheme $J$ over $k$. Give $J$ a smooth,
quasi-compact, quasi-separated group model over $F$ and give the abelian
quotient an abelian scheme model over $F$. Both identifications of the
base changes with the geometric groups are part of the hypotheses.

`toricHom` is the composite of the isomorphism from the split torus to the
kernel with the kernel inclusion. `toricModelIso` uses the canonical split
model over $F$, and `quotientModelIso` takes the underlying group isomorphism
for the chosen quotient model.

`hasCompatibleTateActions` proves `HasCompatibleTateActions` for each prime.
There is a finite intermediate field over which every endomorphism of
$\operatorname{Spec} k$ acts compatibly on the three rational Tate modules,
using precomposition on the models. The two maps are the Tate maps of
`toricHom` and the quotient homomorphism. The proof applies
`exists_finiteField_modelTateAction_pair`. Affineness of the split torus gives
the required finiteness of the first source, and smoothness of the middle
group and abelian quotient models gives local finite presentation of both
targets.
