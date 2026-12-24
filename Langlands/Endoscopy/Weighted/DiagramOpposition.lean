import Langlands.Endoscopy.Weighted.DiagramPlaceRoot

/-! # Opposition on the Galois orbits of restricted roots -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Endoscopy.Weighted
open GroupScheme Nonstandard Principal RootCharacter RootOrbitUnits

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}

theorem diagramRestriction_opposite (α : D.I) :
    diagramRestriction C (D.datum.reflectionPerm α α) = -diagramRestriction C α := by
  unfold diagramRestriction RootPairing.root'
  rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, map_neg]
  rfl

theorem DiagramIndivisible.neg {r : Module.Dual ℤ G.Y} (h : DiagramIndivisible C r) :
    DiagramIndivisible C (-r) := by
  obtain ⟨α,hα,rfl⟩ := h
  refine ⟨D.datum.reflectionPerm α α,?_,diagramRestriction_opposite α⟩
  rintro ⟨β,hβ⟩
  apply hα
  refine ⟨D.datum.reflectionPerm β β,fun y => ?_⟩
  change diagramRestriction C α y = 2 * diagramRestriction C (D.datum.reflectionPerm β β) y
  have he : diagramRestriction C (D.datum.reflectionPerm α α) y =
      2 * diagramRestriction C β y := hβ y
  rw [diagramRestriction_opposite, LinearMap.neg_apply] at he ⊢
  rw [mul_neg, ← he, neg_neg]

namespace DiagramRootChart
variable (R)

private theorem exists_opposite (i : R.Index) :
    ∃! j, ∃ σ, R.translated j σ = -diagramRestriction C (R.orbit i).α := by
  have hr : DiagramIndivisible C (diagramRestriction C (R.orbit i).α) :=
    ⟨_,(R.orbit i).indivisible,rfl⟩
  obtain ⟨α,hα,he⟩ := hr.neg
  obtain ⟨j,⟨σ,hσ⟩,_⟩ := R.existsUnique_orbit α hα
  have hj : R.translated j σ⁻¹ = -diagramRestriction C (R.orbit i).α := by
    rw [translated, inv_inv, ← he]
    exact LinearMap.ext hσ
  exact ⟨j,⟨σ⁻¹,hj⟩,fun k ⟨_,hk⟩ => R.translated_index (hk.trans hj.symm)⟩

/-- The orbit of the negative of a representative. -/
def opposite (i : R.Index) : R.Index := (R.exists_opposite i).exists.choose

theorem translated_opposite (i : R.Index) (τ : Gal(K/F)) :
    ∃ σ, R.translated (R.opposite i) σ = -R.translated i τ := by
  obtain ⟨σ,hσ⟩ := (R.exists_opposite i).exists.choose_spec
  refine ⟨τ * σ, LinearMap.ext fun y => ?_⟩
  rw [translated_mul]
  exact LinearMap.congr_fun hσ _

theorem opposite_eq {i j : R.Index} {σ τ : Gal(K/F)}
    (h : R.translated j σ = -R.translated i τ) : R.opposite i = j := by
  obtain ⟨_,he⟩ := R.translated_opposite i τ
  exact R.translated_index (he.trans h.symm)

@[simp] theorem opposite_twice (i : R.Index) : R.opposite (R.opposite i) = i := by
  obtain ⟨σ,hσ⟩ := R.translated_opposite i 1
  exact R.opposite_eq (show R.translated i 1 = -R.translated (R.opposite i) σ by rw [hσ,neg_neg])

theorem opposite_fixed (i : R.Index) : R.opposite i = i ↔ R.Symmetric i := by
  constructor
  · intro h
    obtain ⟨σ,hσ⟩ := (R.exists_opposite i).exists.choose_spec
    change R.translated (R.opposite i) σ = _ at hσ
    rw [h] at hσ
    exact ⟨σ⁻¹,LinearMap.congr_fun hσ⟩
  · rintro ⟨σ,hσ⟩
    apply (R.exists_opposite i).unique (R.exists_opposite i).exists.choose_spec
    exact ⟨σ⁻¹,by rw [translated,inv_inv]; exact LinearMap.ext hσ⟩

/-- Keep each symmetric orbit and one member of each asymmetric pair. -/
def Retained (i : R.Index) : Prop := ¬WellOrderingRel (R.opposite i) i

theorem retained_or (i : R.Index) : R.Retained i ∨ R.Retained (R.opposite i) := by
  unfold Retained
  rw [opposite_twice]
  exact or_iff_not_imp_left.mpr fun h => asymm_of _ (not_not.mp h)

theorem retained_symmetric {i : R.Index} (h : R.Symmetric i) : R.Retained i := by
  unfold Retained
  rw [(R.opposite_fixed i).mpr h]
  exact irrefl _

theorem symmetric_of_both {i : R.Index} (hi : R.Retained i) (hj : R.Retained (R.opposite i)) :
    R.Symmetric i := by
  unfold Retained at hj
  rw [opposite_twice] at hj
  exact (R.opposite_fixed i).mp ((trichotomous_of WellOrderingRel (R.opposite i) i).resolve_left
    hi |>.resolve_right hj)

variable {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
  [FiniteDimensional F K] [Normal F K] [Normal F Ω]

omit [FiniteDimensional F K] in
theorem opposite_placeRoot {k l : R.Place Ω} (h : R.placeRoot l = -R.placeRoot k) :
    R.opposite k.1 = l.1 := R.opposite_eq h

theorem exists_negative (k : R.Place Ω) : ∃ l : R.Place Ω, R.placeRoot l = -R.placeRoot k := by
  obtain ⟨σ,hσ⟩ := R.translated_opposite k.1 (R.exists_embedding k.1 k.2).choose
  exact ⟨⟨R.opposite k.1,R.embedding _ Ω σ⟩,(R.placeRoot_embedding _ Ω σ).trans hσ⟩

end DiagramRootChart
end Langlands.Endoscopy.Weighted
