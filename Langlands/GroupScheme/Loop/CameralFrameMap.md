# Transport by a map of framed cameral covers

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 2.4.7
and Lemma 3.5.4, uses the dependence of the Kostant centralizer on the
cameral cover. This construction implements the pullback on sections for
any realization of the root subgroup by a `Cameral.Evaluation` with
`IsRoot`.

A `CameralFrameMap d c` carries lifts over $d$ in outer frames to lifts
over $c$ in outer frames. It acts on every test over the base of the two
parameters, commutes with restriction, and respects the combined Weyl and
outer action. The map need not be invertible.

Precomposition carries equivariant families of torus values over $c$ to
families over $d$. If a reflection fixes a framed lift, it also fixes its
image. Thus the value of the corresponding root remains one, so the
precomposed family lies in the represented subgroup. Existence and
uniqueness in the root realization give the homomorphism `pull`.
`eval_pull` computes its values after an arbitrary change of test, and
`pull_naturality` proves compatibility with restriction by injectivity of
evaluation. On a test where the parameters agree and the frame map is
the identity on all further tests, `pull_eq_of_identity` identifies the
restricted sections. The test schemes can be nonreduced.
