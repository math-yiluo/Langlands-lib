# Changing coefficients in gluing data at the marked points

Use the hypotheses and coordinates of `FamilyDiscIndexed` for a smooth
separated curve over a perfect field $k$. Fix `h : CartierDiagramStatement`
as supplied by `cartierDiagramStatement` in `FamilyDiscPatchProof`. Let
$A\to B$ be any map of commutative $k$-algebras and let $G$ be an affine
group scheme over $X_A$. Write $c:X_B\to X_A$ for `curveMap` and
$G_B=c^*G$. For pairs, also fix a $G$-scheme $Z$ over $X_A$.

`indexedTorsorChange` and `indexedPairChange` send patching data over $A$
to patching data over $B$ for $G_B$ and, in the second case, $c^*Z$.
They first use the inverse of the splitting equivalence to assemble the
data on the disjoint unions. They then apply `Patch.BaseChange.pull`
or `Patch.BaseChange.pullPairs` along `FamilyDisc.change`, and split
again over $B$. In particular they use the coefficient maps on power
series and Laurent series. This construction needs no identification
of the completed rings with ordinary tensor products under $A\to B$.

`splitTorsorsChangeIso` and `splitPairsChangeIso` compare splitting
before and after changing coefficients. They use the unit isomorphism
of the source splitting equivalence.

Suppose also that $G$ is flat and locally of finite presentation and,
for pairs, that $Z$ is affine over $X_A$. `indexedTorsorGluingIso` and
`indexedPairGluingIso` identify the following two functors on indexed
data, including morphisms respecting all the puncture identifications.

* Glue over $A$ and pull back along $c$.
* Change coefficients on the indexed data and glue over $B$.

The proof transports the corresponding natural isomorphism from
`FamilyDiscGluing` through the two splitting equivalences. After
precomposing with assembly over $A$, it inserts the composite of
splitting and assembly over $B$ using the target unit isomorphism.
