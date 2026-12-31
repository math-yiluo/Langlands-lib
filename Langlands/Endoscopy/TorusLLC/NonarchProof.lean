import Langlands.Endoscopy.TorusLLC.Statement
import Langlands.Endoscopy.TorusLLC.PadicNatural
import Langlands.Endoscopy.TorusLLC.InducedSection
import Langlands.Endoscopy.TorusLLC.Uniqueness

/-! # Local Langlands correspondence for tori over nonarchimedean local fields -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality
open LocalClassField Weil.Local GroupExtensionPushout TorusPointsTensorGalois FiniteSplitting
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 2500
set_option maxHeartbeats 1200000

variable {p : ℕ} [Fact p.Prime]

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

section Canonical

variable (F : PadicField.{0} p)

private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField

local notation "K" => F.Carrier
local notation "Ω" => AlgebraicClosure F.Carrier
local notation "πW" => nonarchProjection F.Carrier

/-- The identity cocharacter of a Weil restriction recovers geometric reciprocity. -/
theorem padicCorrespondence_induced :
    IsInducedNormalized πW (padicReciprocity F) (padicCorrespondence F) := by
  intro E hE z w
  let B : FiniteIntermediateExtension K := ⟨E, hE⟩
  obtain ⟨A, hg, ha⟩ := exists_padicSplitting F (inducedTorus E) (inducedTorus_isTorus E)
  let L : FiniteIntermediateExtension K :=
    ⟨IntermediateField.normalClosure K ↥(E ⊔ A.field) Ω, inferInstance⟩
  have hL : IsGalois K L.field :=
    inferInstanceAs (IsGalois K (IntermediateField.normalClosure K ↥(E ⊔ A.field) Ω))
  have he : E ⊔ A.field ≤ L.field := IntermediateField.le_normalClosure _
  have h : B.field ≤ L.field := le_sup_left.trans he
  have hs : IsSplitTorus (baseChanged K L.field (inducedTorus E)).toGrp :=
    WeilProductRestriction.isSplitTorus_of_le (le_sup_right.trans he) ha
  let q := padicQuotient F L
  let s := Section.ofSurjective (padicQuotient_surjective F L)
  let H := weilSubgroup πW E
  have hk : q.ker ≤ H := by
    rw [show q.ker = _ from padicQuotient_ker F L]
    exact Subgroup.comap_mono (IntermediateField.fixingSubgroup_antitone h)
  have hz := padicCorrespondence_matches F (inducedTorus E) (inducedTorus_isTorus E) L hs s z
  refine matches_induced_transfer E πW L.field hs (padicQuotient_compatible F L) s
    (padicKernelMap F L) hk hz w (padicReciprocity F E w) ?_
  have hu : (q.subgroupMap H).ker = (weilSubgroup πW L.field).subgroupOf H := by
    rw [Subgroup.ker_subgroupMap, show q.ker = _ from padicQuotient_ker F L]
  exact padicGeometricUnits_transfer F B L h H rfl _ hu _ (fun _ _ => rfl) w

/-- Existence and uniqueness for the canonical topology of a p-adic field. -/
theorem padic_torusLLC (r : Reciprocity πW) (hr : IsGeometricReciprocity K r) :
    ∃! D : Correspondence πW, IsNormalizedTorusLLC πW r D := by
  rw [hr.unique (isGeometricReciprocity_padic F)]
  have hD : IsNormalizedTorusLLC πW (padicReciprocity F) (padicCorrespondence F) :=
    ⟨padicCorrespondence_natural F, padicCorrespondence_induced F⟩
  exact ⟨padicCorrespondence F, hD, fun _ h => normalized_nonarch_eq (isWeilReciprocity_padic F) h hD⟩

end Canonical

private theorem padic_torusLLC_of_data (F : PadicField.{0} p) (T : F.TopologicalData) :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ r : Reciprocity (nonarchProjection F.Carrier), IsGeometricReciprocity F.Carrier r →
      ∃! D : Correspondence (nonarchProjection F.Carrier),
        IsNormalizedTorusLLC (nonarchProjection F.Carrier) r D := by
  rw [T.eq_of_same_padicField F.canonicalTopologicalData]
  exact padic_torusLLC F

/-- The normalized torus correspondence exists uniquely for every geometric reciprocity
family over a characteristic-zero nonarchimedean local field. -/
theorem nonarchTorusLLC : NonarchTorusLLCStatement := by
  intro F _ _ _ _ _
  exact padic_torusLLC_of_data (CharZeroLocalField.padicField F) (CharZeroLocalField.topologicalData F)

end Langlands.Endoscopy.TorusLLC
