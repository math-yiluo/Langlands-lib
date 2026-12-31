import Langlands.Endoscopy.TorusLLC.PadicTransfer
import Langlands.Geometry.Building.KPZeroDatumConstruction
import Langlands.GroupScheme.Torus.WeilProductRestrictionFactorization

/-! # The natural p-adic correspondence for tori -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open LocalClassField LocalClassField.CommonClosure Weil.Local GroupExtensionPushout
open GroupExtensionPushout.Section TorusPointsTensorGalois FiniteSplitting
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 2500
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

local notation "K" => F.Carrier
local notation "Ω" => AlgebraicClosure F.Carrier
local notation "πW" => nonarchProjection F.Carrier

variable (T : CommGroupScheme (Spec (CommRingCat.of F.Carrier))) (hT : IsTorus T.toGrp)
local notation "ρ" => torusAction K Ω T

include hT in
lemma exists_padicSplitting : ∃ E : FiniteIntermediateExtension K, IsGalois K E.field ∧
    IsSplitTorus (baseChanged K E.field T).toGrp := by
  obtain ⟨E, hf, hg, hs⟩ := Geometry.Building.exists_finiteGaloisSplittingField_inside Ω T.toGrp hT
  exact ⟨⟨E, hf⟩, hg, hs⟩

include hT in
private theorem exists_all_matches :
    ∃ D : ordinaryCocycles ρ πW →* (TorusPoints K T →ₜ* ℂˣ),
      IsOrdinaryTorusLLC ρ πW D ∧ ∀ (L : FiniteIntermediateExtension K) [IsGalois K L.field]
        (hl : IsSplitTorus (baseChanged K L.field T).toGrp) (t : Section (padicQuotient F L)) z,
        Matches K L.field T hl πW t (padicKernelMap F L) z (D z).toMonoidHom := by
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := hT.isConnectedReductive_of_fieldSplitting.smooth
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  obtain ⟨E, hg, hs⟩ := exists_padicSplitting F T hT
  let s := Section.ofSurjective (padicQuotient_surjective F E)
  obtain ⟨D, ho, hd⟩ := exists_padicOrdinary F E T hs s
  refine ⟨D, ho, ?_⟩
  intro L hgal hl t z
  let M : FiniteIntermediateExtension K := ⟨E.field ⊔ L.field, inferInstance⟩
  let : IsGalois K M.field := inferInstanceAs (IsGalois K ↥(E.field ⊔ L.field))
  have he : E.field ≤ M.field := le_sup_left
  have hlm : L.field ≤ M.field := le_sup_right
  have hm : IsSplitTorus (baseChanged K M.field T).toGrp :=
    WeilProductRestriction.isSplitTorus_of_le he hs
  let a := Section.ofSurjective (padicQuotient_surjective F M)
  obtain ⟨D', _, hd'⟩ := exists_padicOrdinary F L T hl t
  obtain ⟨B, _, hb⟩ := exists_padicOrdinary F M T hm a
  rw [padic_matches_tower F E M T hs hm he s a (hd z) (hb z),
    ← padic_matches_tower F L M T hl hm hlm t a (hd' z) (hb z)]
  exact hd' z

/-- The p-adic correspondence characterized by matching at every Galois splitting field. -/
def padicCorrespondence : Correspondence πW := fun U hU => (exists_all_matches F U hU).choose

theorem padicCorrespondence_matches (L : FiniteIntermediateExtension K) [IsGalois K L.field]
    (hl : IsSplitTorus (baseChanged K L.field T).toGrp) (t : Section (padicQuotient F L))
    (z : ordinaryCocycles ρ πW) : Matches K L.field T hl πW t (padicKernelMap F L) z
      (padicCorrespondence F T hT z).toMonoidHom :=
  (exists_all_matches F T hT).choose_spec.2 L hl t z

theorem padicCorrespondence_natural : IsNaturalCorrespondence πW (padicCorrespondence F) := by
  refine ⟨fun U hU => (exists_all_matches F U hU).choose_spec.1, ?_⟩
  intro A B hA hB f z y hy x
  let := hA.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := hB.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom A.toGrp.X.hom
  let := isAffine_of_isAffineHom B.toGrp.X.hom
  obtain ⟨E, hg, hs⟩ := exists_padicSplitting F A hA
  obtain ⟨L, hgal, hl⟩ := exists_padicSplitting F B hB
  let M : FiniteIntermediateExtension K := ⟨E.field ⊔ L.field, inferInstance⟩
  let : IsGalois K M.field := inferInstanceAs (IsGalois K ↥(E.field ⊔ L.field))
  have ha : IsSplitTorus (baseChanged K M.field A).toGrp :=
    WeilProductRestriction.isSplitTorus_of_le (show E.field ≤ M.field from le_sup_left) hs
  have hb : IsSplitTorus (baseChanged K M.field B).toGrp :=
    WeilProductRestriction.isSplitTorus_of_le (show L.field ≤ M.field from le_sup_right) hl
  let s := Section.ofSurjective (padicQuotient_surjective F M)
  exact Matches.natural K M.field A ha πW (padicQuotient_compatible F M) s (padicKernelMap F M)
    B f hb (padicCorrespondence_matches F A hA M ha s y)
    (padicCorrespondence_matches F B hB M hb s z) hy x

end Langlands.Endoscopy.TorusLLC
