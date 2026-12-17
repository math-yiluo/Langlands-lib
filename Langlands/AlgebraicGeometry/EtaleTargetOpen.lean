import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # The open in the target over which a morphism is étale -/

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace Langlands.AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The largest open of the target over which the whole morphism is étale. -/
noncomputable def etaleTargetOpen : Y.Opens := sSup {U : Y.Opens | Etale (f ∣_ U)}

theorem mem_etaleTargetOpen {y : Y} : y ∈ etaleTargetOpen f ↔
    ∃ U : Y.Opens, Etale (f ∣_ U) ∧ y ∈ U :=
  TopologicalSpace.Opens.mem_sSup

local instance : IsZariskiLocalAtTarget @Etale.{u} :=
  HasRingHomProperty.instIsZariskiLocalAtTarget _

private theorem restrict_twice (U V : Y.Opens) (h : V ≤ U) :
    Etale ((f ∣_ U) ∣_ (U.ι ⁻¹ᵁ V)) ↔ Etale (f ∣_ V) := by
  have : MorphismProperty.RespectsIso @Etale.{u} :=
    Etale.etale_isStableUnderBaseChange.respectsIso
  have he : U.ι ''ᵁ (U.ι ⁻¹ᵁ V) = V := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι]
    exact inf_eq_right.mpr h
  exact (MorphismProperty.arrow_mk_iso_iff @Etale.{u}
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V))).trans
    (MorphismProperty.arrow_mk_iso_iff @Etale.{u} (morphismRestrictEq f he))

instance etale_restrict_etaleTargetOpen : Etale (f ∣_ etaleTargetOpen f) := by
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
  intro y
  obtain ⟨V, hV, hy⟩ := (mem_etaleTargetOpen f).mp y.2
  exact ⟨(etaleTargetOpen f).ι ⁻¹ᵁ V, hy, (restrict_twice f _ V (le_sSup hV)).mpr hV⟩

theorem le_etaleTargetOpen_iff {V : Y.Opens} : V ≤ etaleTargetOpen f ↔ Etale (f ∣_ V) := by
  refine ⟨fun h ↦ (restrict_twice f _ V h).mp ?_, fun h ↦ le_sSup h⟩
  exact IsZariskiLocalAtTarget.restrict (etale_restrict_etaleTargetOpen f) _

end Langlands.AlgebraicGeometry
