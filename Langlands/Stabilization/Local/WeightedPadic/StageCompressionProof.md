# Restriction of the chamber trace in stages

`stageCompression` constructs a full block compression at outer parameter
zero from one for the composite induction at parameter $\nu$. It also proves
the induced chamber comparison under `StageOperators` and regularity at
these parameters. The operator matching hypothesis is used only for that
last comparison.

## Fixed spaces and the test operator

The embeddings and twisted origins of all charts agree with the prescribed
ones, so the base charts satisfy `SameComposite`. Together with `G.base`,
`compositeRadical` and `StageNormalization.of_roots` give the normalization
for the pair of parameters $(0,\nu)$. Choose the compact models supplied by
`twistedInduction`. The section equivalence $J$ in `twistedStages` evaluates
the inner section at $1$. On the shared compact subgroup this holds without
applying either reconstruction map, by `SameRestriction`.

At either level, membership in the range of the full block inclusion equals
invariance under the right action of the level subgroup. In fact reconstruction
at zero is the identity by uniqueness, and the action of the compact subgroup
is the same at every parameter. Since $J$ intertwines the two right actions,
`StageCompression.fixed` restricts it to a linear equivalence $i$ with
$q i = J p$ for the outer and composite block inclusions $p,q$.

For the given compression factor $U_A$, use $i^{-1} U_A J$ as the new factor.
The integrated operator identity in `twistedStages` gives the required
factorization. Uniqueness of reconstruction and of induction extends it to
every allowed choice of the two maps. Composing with $p$ identifies the
resulting test operators by conjugation through $i$.

## Chamber operators

For each chamber choose its extension and the two comparisons supplied by
`StageOperators`. The nonzero constant scaling of the forward operator
cancels in the quotient of its shifted value by its base value. For the
product of opposite and forward operators, the two scales multiply.
Smoothness and invertibility at zero give invertibility of both products
near zero. The common scale then cancels between the product at zero and
the inverse product at the half shift. Extension of parameters is linear
and continuous, so this argument applies on a neighborhood of zero in the
outer parameter space. This proves `StageOperators.chamber_germ`.

The raw composite chamber trace agrees near zero with a family satisfying
the wall identities. Hence any allowed chamber extension computes the same
induced germ. Conjugate the composition of the chamber operator and the test
operator by $i$ and use invariance of the finite trace. `compares_of_raw`
expresses the equality as the single-coefficient case of `Compares`, with
no root corrections.
