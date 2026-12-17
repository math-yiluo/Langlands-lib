import Langlands.AlgebraicGeometry.NormalizationAction
import Langlands.AlgebraicGeometry.CurveNormalizationProof
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic

/-!
# Lifting group actions to a finite normalization
-/

open CategoryTheory AlgebraicGeometry

universe u v

namespace Langlands.AlgebraicGeometry

variable {Y Z : Scheme.{u}} [IsNoetherian Y] {ξ : Z ⟶ Y}

/-- Comparing the normalization with its composite with an automorphism gives the unique lift. -/
theorem IsCurveNormalization.existsUnique_aut [IsReduced Y]
    (h : IsCurveNormalization ξ) (a : Aut Y) :
    ∃! b : Aut Z, b.asIso.hom ≫ ξ = ξ ≫ a.asIso.hom := by
  have : IsFinite ξ := h.1
  have ha : IsCurveNormalization (ξ ≫ a.asIso.hom) :=
    (isCurveNormalization_iff _).mpr
      ⟨inferInstance, h.2.1, h.isBirational.comp (isBirational_of_iso a.asIso)⟩
  obtain ⟨e, he, hu⟩ := ha.existsUnique_iso h
  exact ⟨Aut.of e, he, fun b hb ↦ Aut.ext (hu b.asIso hb)⟩

/-- Over a normal open, the restricted normalization agrees with the identity. -/
theorem IsCurveNormalization.isIso_morphismRestrict (h : IsCurveNormalization ξ)
    (V : Y.Opens) [IsNormal V.toScheme] : IsIso (ξ ∣_ V) := by
  have : IsFinite ξ := h.1
  have : IsNormal Z := h.2.1
  have : IsNoetherian V.toScheme := {
    toIsLocallyNoetherian := inferInstance
    toCompactSpace := isCompact_iff_compactSpace.mp
      (TopologicalSpace.NoetherianSpace.isCompact (V : Set Y)) }
  have hV : IsCurveNormalization (ξ ∣_ V) :=
    (isCurveNormalization_iff _).mpr
      ⟨inferInstance, inferInstance, h.isBirational.morphismRestrict V⟩
  have hid : IsCurveNormalization (𝟙 V.toScheme) :=
    (isCurveNormalization_iff _).mpr
      ⟨inferInstance, inferInstance, isBirational_of_iso (Iso.refl _)⟩
  obtain ⟨e, he, _⟩ := hV.existsUnique_iso hid
  rw [← he, Category.comp_id]
  infer_instance

/-- The unique lifts preserve the group laws and give the unique equivariant action. -/
theorem normalizationAction : NormalizationActionStatement.{u, v} := by
  intro Γ _ Y Z _ _ ξ h
  refine ⟨fun ρ ↦ ?_, fun V _ ↦ h.isIso_morphismRestrict V⟩
  have lift (g : Γ) := h.existsUnique_aut (ρ g)
  choose σ hσ using fun g ↦ (lift g).exists
  have hone : σ 1 = 1 := (lift 1).unique (hσ 1) (by simp)
  have hmul (g k : Γ) : σ (g * k) = σ g * σ k := by
    apply (lift (g * k)).unique (hσ _)
    rw [map_mul]
    change ((σ k).asIso.hom ≫ (σ g).asIso.hom) ≫ ξ = ξ ≫ (ρ k).asIso.hom ≫ (ρ g).asIso.hom
    rw [Category.assoc, hσ, ← Category.assoc, hσ, Category.assoc]
  let ρ' : Γ →* Aut Z := { toFun := σ, map_one' := hone, map_mul' := hmul }
  refine ⟨ρ', hσ, fun τ hτ ↦ ?_⟩
  exact MonoidHom.ext fun g ↦ (lift g).unique (hτ g) (hσ g)

end Langlands.AlgebraicGeometry
