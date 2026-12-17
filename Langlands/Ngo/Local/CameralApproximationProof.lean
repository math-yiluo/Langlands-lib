import Langlands.Ngo.Local.CameralApproximation
import Langlands.Ngo.Local.DiscCoverApproximationProof
import Langlands.Ngo.ToralTwistCoverProof

/-! # Proof of equivariant approximation of cameral covers on a disc

`CameralApproximationStatement` is the specialization of
`DiscCoverApproximationStatement` to the twisted cameral cover, its twisted Weyl
group and a generically regular integral parameter. The finiteness, flatness and
étaleness inputs come from `ToralTwistCoverStatement`. -/

set_option autoImplicit false

universe u v w z

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.AlgebraicGeometry

noncomputable section

namespace Langlands.Ngo.Local.CameralApproximation

/-- The cameral statement follows from the geometry of the twisted cover and the
approximation statement for finite flat families on the disc. -/
theorem of_statements (hT : ToralTwistCoverStatement.{u, v, w, z})
    (hD : DiscCoverApproximationStatement.{u}) :
    CameralApproximationStatement.{u, v, w, z} := by
  intro k kv _ _ _ _ _ X _ _ _ ι _ Y _ _ _ P _ b hb D _ ρ α A W a ha
  obtain ⟨hfin, hflat, -, het⟩ := hT k P b hb (discStructure k kv) ρ α A
  obtain ⟨g, hg⟩ := ha
  exact hD k kv W.group.X.left A.space.bundle.left A.base.bundle.left W.group.X.hom
    A.cover.left A.base.bundle.hom _ _ a.left W.finite
    (Etale.iff_flat_and_formallyUnramified.mp W.etale).1 hfin hflat (Over.w a)
    (etale_generic_pullback A.cover.left a.left (discGenericPoint kv) A.regular het g hg)

/-- The cameral statement follows from the geometry of the twisted cover, using the
proved approximation statement for finite flat families on the disc. -/
theorem of_toralTwistCover (hT : ToralTwistCoverStatement.{u, v, w, z}) :
    CameralApproximationStatement.{u, v, w, z} :=
  of_statements hT discCoverApproximation

/-- Equivariant approximation of the twisted cameral cover on a disc
(Ngô, Lemme 3.5.2). -/
theorem cameralApproximation : CameralApproximationStatement.{u, v, w, z} :=
  of_toralTwistCover Langlands.Ngo.toralTwistCover

end Langlands.Ngo.Local.CameralApproximation
