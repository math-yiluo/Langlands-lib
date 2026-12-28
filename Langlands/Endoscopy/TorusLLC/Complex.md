# The complex torus correspondence

The Weil group is \(\mathbb C^\times\) and `complexProjection` is
trivial. The convention in `complexReciprocity` identifies the Weil group
with complex units by the identity. `complexFamily` gives the normalized
correspondence on all complex tori, including uniqueness and the
abelianization property. Its two laws on fundamental group coordinates are

* `complexTorusLaw` for identity reciprocity,
* `oppositeComplexTorusLaw` for inverse reciprocity.

## Construction on cocharacters

Every torus over \(\mathbb C\) is split, by
`IsTorus.isRelativeTorus` and
`RelativeTorus.IsTorus.isSplitTorus_of_isAlgClosed`. For a split torus,
`cocharacterLattice.baseChangeEquiv` identifies the lattice over the
ground field with the geometric lattice used for the dual torus. Applying
`trivialCorrespondence` with this identification gives `complexCorrespondence`.
Its evaluation formula is `complexCorrespondence_apply`. If \(\nu\) is a
complex cocharacter, \(\bar\nu\) its extension to the chosen algebraic
closure, and \(u\in\mathbb C^\times\), then
\[
  L_T(z)(\nu(u))=z(u)(\bar\nu).
\]
The ordinary correspondence for the trivial projection gives surjectivity,
the fibre criterion and equivalence of boundedness with unitarity. Base
change commutes with composition by any torus morphism. This supplies the
compatibility needed by `trivialCorrespondence_natural`.

## Normalization on Weil restrictions

For a finite intermediate extension \(E/F\) in the algebraic closure,
the scalar cocharacter of \(\operatorname{Res}_{E/F}\mathbb G_m\)
sends \(u\in F^\times\) to its image in \(E^\times\). To check this on
the actual affine point carrier, `inducedPointsEquiv_scalar` uses the
affine sections isomorphism to pass from global sections to coordinates.
`WeilGm.scalar_points` and `WeilGm.scalarUnits_naturality` give the tensor
\(1\otimes u\). The right unit isomorphism sends it to \(u\cdot 1_E\).

In characteristic zero with \(F\) algebraically closed, every element of
\(E\) is a scalar. Thus the inclusion of \(E\) into the closure is the
only \(F\)-embedding. In the embedding coordinates the extended scalar
cocharacter has every entry equal to one by
`WeilGm.separableEmbeddingCocharacterEquiv_scalarHom`. Hence it equals the
indicator of the inclusion. This proves `baseChange_scalar_eq_identity`.
Specializing the two calculations to \(\mathbb C\) gives the
identity-embedding formula in `complexCorrespondence_normalized`.

## Reciprocity, uniqueness and comparison

For each finite \(E/\mathbb C\), the scalar map to \(E\) is bijective by
algebraic closedness, and continuous for the module topology. The map on
units is therefore continuous and bijective. Every element of the Weil
group fixes \(E\) under the trivial projection. `complexReciprocity_abelianization`
proves surjectivity and identifies the kernel with the closed commutator
subgroup, since both are trivial. Applying `normalized_algClosed_eq` gives
uniqueness of the family with this normalization.

`complexTorusLaw_assign` identifies evaluation in the fundamental group
presentation with `complexCorrespondence` under `cocharacterCocycle` and
`rationalPointsMulEquiv`. The general inversion construction on
`NormalizedFamily` gives the opposite normalization.
`oppositeComplexTorusLaw_assign` states the resulting pointwise inversion
on fundamental group coordinates.
