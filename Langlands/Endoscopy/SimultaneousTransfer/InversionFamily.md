# Simultaneous transfer for the local family of inversion data

`Inversion.family_transfer` proves `NonarchimedeanStatement` for the local
family of the split multiplicative group twisted by inversion over a finite
extension $F$ of $\mathbf Q_p$. The field has its canonical topology and
$F^\times$ has any Borel Haar measure. Both the source and the auxiliary
targets use tests on rational points of group schemes. The source and
auxiliary characters are trivial.

This is the explicit toral case of Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.1.5 pp. 8–9, I.2.1–2 pp. 27–33,
I.2.4–6 pp. 34–40 and I.4.11(i) pp. 95–96
(`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
[Inversion](Inversion.md) explains the reduction of the endoscopic data
to the quadratic graphs in the split dual torus times the Weil group.

## The family and its action

The elliptic and extended indices of `family` are both the quadratic Weil
graphs, a finite set with more than one member by `finiteGraphs` and
`nontrivialGraphs`. For each graph the endoscopic group is trivial and
the auxiliary quotient is its identity. The source torus and this target
have no proper Levi subgroups. Thus the top embedding is the identity,
with empty types of proper occurrences on both sides. Each top coordinate
uses [the local matching](InversionMatching.md) with the pinned norm,
compatible neutral measures and normalized graph factor.

Only the image of the automorphism action enters the diagram. For these
data the graph is unchanged by dual conjugation and the action on the
stable quotient is trivial. `PointTarget.symmetry` uses the identity
comparison with multiplier one. It preserves both Haar measures, commutes
with the actions on points and fixes every auxiliary test. This singleton
set of comparisons is closed under products and inverses on tests and
induces the trivial subgroup on stable classes. In `compatible` a linked
pair has equal source coordinates and equal target points, so both the
ratio and the absolute normalization are preserved.

## The transform and simultaneous prescription

`familyDiagram` uses `normDensity.laws.toDescentLaws` in the local diagram
construction. `familyTransform` composes the linear equivalence of
[InversionGraphTransfer](InversionGraphTransfer.md) with the change of
coordinates from the scalar point quotient to the actual stable quotient
in [PointStable](PointStable.md). Evaluation on the unique regular lift
recovers the scalar. By `graphMatching_row` the resulting equivalence
satisfies every transfer equation, including the common choice of rational
representatives. Lifting the individual output classes supplies matching
auxiliary tests. Uniqueness on the local family then identifies its
descended transfer with this equivalence.

More explicitly, `family_prescribe` takes arbitrary auxiliary tests $g_H$
for all graphs $H$. Apply the inverse equivalence to the family of their
stable classes and lift the resulting source class once. This gives a
single Schwartz–Bruhat function $f$ whose matching row at every $H$ is
the stable orbital integral of $g_H$. In particular transfer is injective
and onto the product. Every family satisfies the fixed-space equations and
both empty sets of restriction equations. The simultaneous space and its
projection are therefore the full products, and both cuspidal spaces are
full as well. This computation uses no assertion of individual transfer
existence beyond the matching equations proved for the explicit transform.
