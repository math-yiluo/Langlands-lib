# Reading coefficients on transported geometric bases

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
pp. 18–19 and 21–22, identifies the tests and bases for a $z$-extension
and reads (2.1), (2.3) and (2.4) off equal linear forms. `BasisTransport`
isolates the identification and `BasisTransport.compare` proves the
coefficient extraction step on distribution spaces over a fixed finite
set of places.

## Hypotheses

The test spaces for two global $K$-groups with central data are linearly
identified. An admissible test lifts to an admissible test. A test is
stably null exactly when its lift is stably null. There are bijections
of the geometric semisimple parts and of the ordinary and extended
endoscopic labels in corresponding parts. The basis distributions have
equal evaluations on corresponding tests, with no scalar multiplier.
This requires compatible normalization of the distributions, including
their measures. If a test support meets the locus of a part, its lifted
support must meet the corresponding locus.

These are local hypotheses on the chosen models. This result does not
construct the test isomorphism or the correspondences from a morphism of
groups. It applies to the full ordinary basis and the full extended
endoscopic basis. In particular it imposes no orbital restriction.

## Proof

`stable_iff` uses the equivalence of stable kernels and surjectivity of
the test map. Define `pull` using the ordinary bases. Equality of
evaluations on these bases extends by linearity to the entire space of
distributions in each part. Applying this equality on the endoscopic
bases shows that they define the same pullback. The coordinate identities
`repr_A` and `repr_B` follow by reindexing.

`blocks` pulls back a family of distributions one part at a time.
The bijection of parts reindexes its sum. To prove `finite`, cover a
bounded set by finitely many test supports. The union of the lifted
supports is bounded and meets every corresponding locus met downstairs.
The bijection of parts therefore carries local finiteness back to the
original space.

`compare` assumes local finiteness of both families, constancy of the
Weyl tuple on the original parts in the sense of
`WeylConstant`, and `LocalVariation` in the elliptic range downstairs.
The difference of the original family and the pullback is locally
finite. Its sum vanishes on admissible tests by the assumed equality
of the two forms. The separation criterion of `localization` in
`Langlands.Stabilization.Geometric.LocalizationProof` makes this
difference zero in each admissible part.
