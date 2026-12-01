# Representability of the Picard functor of a proper scheme over a field

`Langlands.AlgebraicGeometry.Picard.FieldPicardFunctorRepresentabilityStatement`
is the theorem of Murre and Oort: the relative Picard functor of a proper
scheme over a field is represented by a separated scheme locally of finite
type over the field. It is stated for the Picard functor
`AlgebraicGeometry.picardFunctor` of the WeilConjectures package. The module
states the proposition and does not prove it.

## Statement

The universe is `u`. For a field `k`, a scheme `Y` and a proper morphism
`p : Y ⟶ Spec k` (`IsProper p`), there is a `k`-scheme `Q : Over (Spec k)`
such that

- `Q.hom` is separated and locally of finite type;
- `(picardFunctor p).obj.RepresentableBy Q` is nonempty: there is a
  bijection `(T ⟶ Q) ≃ Pic_{Y/k}(T)`, natural in the `k`-scheme `T`.

Here `AlgebraicGeometry.picardFunctor p`
(`WeilConjectures/AlgebraicGeometry/Picard/Defs.lean`) is the fppf
sheafification, on the category of schemes over `k` with the fppf topology
`Scheme.fppfTopology.over (Spec k)`, of the presheaf `T ↦ Pic (Y ×_k T)` of
isomorphism classes of invertible modules on the fibre product
(`AlgebraicGeometry.Scheme.Pic`).

## Relation to the sources

Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), registered as
`bosch-lutkebohmert-raynaud-1990-neron-models` (printed page `p` is PDF page
`p + 7`).

- §8.1 (printed pp. 201–202, PDF pp. 208–209): the relative Picard functor
  `Pic_{X/S}` is the fppf sheaf associated to `T ↦ Pic (X ×_S T)`.
- §8.2, Theorem 3 (Murre, Oort; printed p. 211, PDF p. 218): for a proper
  scheme `X` over a field `k`, `Pic_{X/k}` is representable by a scheme which
  is locally of finite type over `k`.

The representing scheme is a group scheme over `k`, since `Pic_{X/k}` is a
sheaf of groups; a group scheme locally of finite type over a field is
separated, because its unit section is a `k`-rational point, hence closed,
and the diagonal is the preimage of the unit section under
`(g, h) ↦ g h⁻¹`. This gives the separatedness in the statement.

The Library module
`Langlands/AlgebraicGeometry/Picard/FieldPicardSheafRepresentabilityStatement.lean`
states the same theorem for the Library's own fppf relative Picard sheaf
`Langlands.AlgebraicGeometry.Picard.RelativePicard.classSheafPresheaf`, built
from the Library's Picard groups of the fibre products `T ×_S X`. This module
is about the WeilConjectures `picardFunctor`, which is the functor used by
`Langlands.AbelianScheme.IsPicardIdentityComponent`; it contains no comparison
between the two sheaves.
