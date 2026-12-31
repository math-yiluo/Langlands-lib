import Langlands.Endoscopy.Weighted.FacetApartmentTranslation
import Langlands.Endoscopy.Weighted.FacetChamberDictionary
import Langlands.Endoscopy.Weighted.FacetIwahoriFactors
import Langlands.BruhatTits.Unipotent.ParabolicPointContraction

/-! # A translation along the ray of a rational parabolic -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard Filter
open Langlands.BruhatTits.DynamicUnipotentContainment
open scoped CategoryTheory.MonObj ValuativeRel _root_.Topology

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
set_option synthInstance.maxHeartbeats 140000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B} {t : Transport R k}

local notation "GmF" => GroupScheme.Gm (Spec (CommRingCat.of F))
local notation "gmUnit" => Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of F)))

namespace ApartmentTranslation

/-- The inverse uniformizer in an apartment cocharacter realizes the translation
by its integral pairing, viewed in the rational apartment. -/
theorem exists_lift {C : Chart R P} {ν : (GmF).toGrp ⟶ C.G} {w : D.X →ₗ[ℤ] ℤ}
    (ht : C.Realizes t) (hν : C.InApartment ν w) (s : rationalPoints (GmF).toGrp)
    (hs : (Plancherel.fieldOrderUnits F (gmUnit s)).toAdd = -1) (v₀ : ToralPoint D ℚ) :
    ∃ (l : ToralPoint D ℚ) (a : t.iwahoriWeyl v₀),
      (∀ χ, l χ = (w χ : ℚ)) ∧ t.IsTranslation a l ∧ C.Lifts t a (rationalPoints.map ν s) := by
  let l : ToralPoint D ℚ := (Int.castAddHom ℚ).toIntLinearMap.comp w
  have hcast (χ) : l χ = (w χ : ℚ) := rfl
  have hfix := hν.weight_transport ht
  have hl : l ∈ t.translations := by
    refine ⟨fun τ χ => ?_, w, fun τ => ?_, fun χ _ _ => hcast χ⟩
    · rw [hcast, hcast, hfix τ χ]
    · have he : w.comp (t.weight τ).toLinearMap = w := LinearMap.ext (hfix τ)
      rw [he, sub_self]
      exact t.leviRelations.zero_mem
  obtain ⟨a, ha⟩ := Transport.exists_iwahoriWeyl_translation v₀ hl
  refine ⟨l, a, hcast, ha, fun v hv => ?_⟩
  rw [ha v hv]
  refine carries hν s (fun χ => ?_) v
  simp [hs, hcast]

end ApartmentTranslation

namespace Inherited.Parabolic

private theorem tends_to_zero (u : Fˣ)
    (hu : Plancherel.fieldOrderUnits F u = Multiplicative.ofAdd 1) :
    Tendsto (fun n : ℕ => (u : F) ^ n) atTop (𝓝 0) := by
  have hlt : ValuativeRel.valuation F (u : F) < 1 := by
    rw [← (ValuativeRel.valuation F).vlt_one_iff, ← FML.ord_lt_ord_iff F 1 (u : F),
      FML.ord_one, Plancherel.fieldOrderUnits_ord, hu]
    simp
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  have : MulArchimedean (ValuativeRel.ValueGroupWithZero F) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  exact Valued.tendsto_zero_pow_of_v_lt_one hlt

variable {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {W : Words I} {v₀ c₀ : ToralPoint D ℚ}
  {Y : Inherited t S W v₀ e P}

/-- The inverse of a contracting cocharacter value lifts a translation whose negative
roots are negative on the direction from the special point into the adapted alcove. -/
theorem exists_ray (J : Y.Parabolic T q) (hc : t.Adapted v₀ c₀ q) :
    ∃ (ν : (GmF).toGrp ⟶ Y.C.G) (w : D.X →ₗ[ℤ] ℤ) (u : Fˣ)
      (s : rationalPoints (GmF).toGrp) (l : ToralPoint D ℚ) (a : t.iwahoriWeyl v₀),
      Y.C.InApartment ν w ∧ Tendsto (fun n : ℕ => (u : F) ^ n) atTop (𝓝 0) ∧
      cocharPoint ν u = (rationalPoints.map ν s)⁻¹ ∧ (∀ χ, l χ = (w χ : ℚ)) ∧
      t.IsTranslation a l ∧ Y.C.Lifts t a (rationalPoints.map ν s) ∧
      (∀ j : R, l (D.datum.root j) < 0 → (c₀ - v₀) (D.datum.root j) < 0) ∧
      (∀ g ∈ parabolicPoints ν, g ∈ (rationalPoints.map J.Q.p).range) := by
  obtain ⟨ν, hν, hp, -⟩ := J.restricts.exists_cocharacter J.Q
  obtain ⟨u, hu⟩ := Plancherel.fieldOrderUnits_surjective F (Multiplicative.ofAdd 1)
  let s : rationalPoints (GmF).toGrp := (gmUnit).symm u⁻¹
  have hs : (Plancherel.fieldOrderUnits F (gmUnit s)).toAdd = -1 := by
    simp only [s, MulEquiv.apply_symm_apply, map_inv, hu, toAdd_inv,
      toAdd_ofAdd]
  obtain ⟨l, a, hl, ha, hLift⟩ := ApartmentTranslation.exists_lift Y.realizes hν s hs v₀
  refine ⟨ν, _, u, s, l, a, hν, tends_to_zero u hu, ?_, hl, ha, hLift, ?_, ?_⟩
  · change cocharPoint ν u = (cocharPointHom ν u⁻¹)⁻¹
    rw [map_inv, inv_inv, cocharPointHom_apply]
  · intro j hj
    rcases lt_trichotomy ((c₀ - v₀) (D.datum.root j)) 0 with h | h | h
    · exact h
    · have hdir : t.RationalDirection l := by
        intro τ χ
        rw [hl, hl, hν.weight_transport Y.realizes τ χ]
      have hz := (hc.2.2.1 j h).2 l hdir
      exact (hj.ne hz).elim
    · have hnonneg := (J.mem_roots_iff j).mp (hc.2.2.2 j h)
      rw [hl] at hj
      exact (hj.not_ge (Int.cast_nonneg hnonneg)).elim
  · intro g hg
    change g ∈ (Dynamic.parabolic ν).rationalPoints at hg
    rw [← hp.2] at hg
    exact hg

end Inherited.Parabolic
end Langlands.Endoscopy.Weighted.Facet
