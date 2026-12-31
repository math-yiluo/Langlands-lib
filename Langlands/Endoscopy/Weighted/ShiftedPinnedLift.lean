import Langlands.Endoscopy.Weighted.LiePinnedUpperTorus
import Langlands.Endoscopy.Weighted.ShiftedPinnedCharacter
import Langlands.GroupScheme.ConjugacyBaseChange

/-! # The lift of the coroot lattice to the ambient torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open GeometricLie RationalLie Nonstandard GeometricIntegralForms LocalDuality CentralProjection
open scoped _root_.CategoryTheory.MonObj ValuativeRel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

private theorem post_groupHom {F K : Type} [Field F] [Field K] [Algebra F K]
    {T U : CommGroupScheme (Spec (CommRingCat.of F))} (f : T ⟶ U) (y : Lattice F K T) :
    CommGroupScheme.groupHom (post F K f y) = CommGroupScheme.groupHom y ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map (CommGroupScheme.groupHom f) := rfl

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {M : DiagramPinned F (SeparableClosure F)} {X : Space M.group}
  {T₀ : CommGroupScheme (Spec (CommRingCat.of F))} {B : ShiftedClass M X}
  (L : B.PinnedChart T₀) {G : GroupScheme (Spec (CommRingCat.of F))}
  {i : B.n.group ⟶ G} {P : B.TorusPlacement i}
local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- The image in the lower Levi of the conjugator for the upper Lie orbit. -/
def lowerConjugator : rationalPoints ((𝔹).obj B.n.group) :=
  sectionOver Ω L.Z.splitting.g ≫ ((𝔹).map B.D.f).hom.hom

namespace AmbientCoordinates
variable {L} (a : L.AmbientCoordinates P)

private theorem post_square (y : M.datum.Y) :
    CommGroupScheme.groupHom (a.l (B.I.maps.f y)) ≫ (𝔹).map P.t =
    CommGroupScheme.groupHom (L.Z.upperCoord y) ≫ (𝔹).map a.A.u ≫ (𝔹).map B.D.f ≫
      (𝔹).map i := by
  have he : post F Ω (P.differential a.A ≫ (Additive.ofMul P.intoTorus : P.S ⟶ P.T))
      (L.Z.upperCoord y) = a.l (B.I.maps.f y) := a.lift y
  rw [← he, post_groupHom, Category.assoc, ← Functor.map_comp]
  change _ ≫ (𝔹).map ((CommGroupScheme.groupHom (P.differential a.A) ≫ P.intoTorus) ≫ P.t) = _
  rw [Category.assoc, P.intoTorus_comp, ← Category.assoc, P.differential_comp,
    Category.assoc, Functor.map_comp, Functor.map_comp]

private theorem pinned_square (y : M.datum.Y) :
    CommGroupScheme.groupHom (L.Z.upperCoord y) ≫ (𝔹).map a.A.u ≫ (𝔹).map B.D.f ≫
      (((𝔹).obj B.n.group).innerIso L.lowerConjugator).hom =
    CommGroupScheme.groupHom (B.D.inner (B.I.lattice.e y)) ≫ (𝔹).map B.n.pin.inclusion := by
  have hu := L.Z.upper_square a.A rfl y
  have ht : CommGroupScheme.groupHom y ≫ (𝔹).map M.pin.inclusion ≫ (𝔹).map B.D.f =
      CommGroupScheme.groupHom (B.D.inner (B.I.lattice.e y)) ≫ (𝔹).map B.n.pin.inclusion :=
    B.D.torus y
  rw [lowerConjugator, ← GroupScheme.innerIso_hom_comp, ← Category.assoc ((𝔹).map a.A.u),
    ← Category.assoc, hu, Category.assoc, ht]

/-- In ambient coordinates the coroot lattice of the barred group is realized
by the lower pinned torus conjugated back by the splitting element. -/
theorem lower_lift (z : B.g.datum.Y) (hz : z ∈ corootLattice B.g.datum) :
    CommGroupScheme.groupHom (a.l (B.I.lattice.g z)) ≫ (𝔹).map P.t =
    CommGroupScheme.groupHom (B.D.inner z) ≫ (𝔹).map B.n.pin.inclusion ≫
      (((𝔹).obj B.n.group).innerIso L.lowerConjugator).inv ≫ (𝔹).map i := by
  rw [← B.I.lattice.cover] at hz
  obtain ⟨y, rfl⟩ := hz
  rw [B.I.lattice.lift, a.post_square, ← Category.assoc _ ((𝔹).map B.n.pin.inclusion),
    ← a.pinned_square, Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc]

end AmbientCoordinates
end Langlands.Endoscopy.Weighted.ShiftedClass.PinnedChart
