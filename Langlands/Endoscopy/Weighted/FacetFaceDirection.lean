import Langlands.Endoscopy.Weighted.FacetWeightSplitReduction
import Langlands.Endoscopy.Weighted.FacetChartDirection

/-! # Refinement of parabolic signs by an integral direction -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped RealInnerProductSpace CategoryTheory.MonObj

universe i x y r u v
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12000

variable {D : BasedDatum.{i,x,y}} {I R S T q : Set D.I} {k : Type r} [Field k]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {e : V ≃ₗ[ℝ] RealCocharacters D} {t : Transport R k}

/-- A multiplier larger than the absolute value of the form on every root. -/
def rootMultiplier (D : BasedDatum.{i,x,y}) (d : D.X →ₗ[ℤ] ℤ) : ℤ :=
  letI := Fintype.ofFinite D.I
  (∑ a : D.I, |d (D.datum.root a)|) + 1

theorem rootMultiplier_gt (d : D.X →ₗ[ℤ] ℤ) (a : D.I) :
    |d (D.datum.root a)| < rootMultiplier D d := by
  let := Fintype.ofFinite D.I
  have h := Finset.single_le_sum (f := fun b : D.I => |d (D.datum.root b)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ a)
  exact lt_add_of_le_of_pos h zero_lt_one

/-- On roots, use the sign of `m` unless it vanishes, then use the sign of `d`. -/
def refineDirection (D : BasedDatum.{i,x,y}) (m d : D.X →ₗ[ℤ] ℤ) : D.X →ₗ[ℤ] ℤ :=
  rootMultiplier D d • m + d

private theorem signed_sum {c a b : ℤ} (h : |b| < c) :
    (c * a + b = 0 ↔ a = 0 ∧ b = 0) ∧
      (0 ≤ c * a + b ↔ 0 < a ∨ (a = 0 ∧ 0 ≤ b)) := by
  have hc := (abs_nonneg _).trans h.le
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have hneg := mul_le_mul_of_nonneg_left (show a ≤ -1 by omega) hc
    rw [mul_neg_one] at hneg
    omega
  · simp [ha]
  · have hpos := mul_le_mul_of_nonneg_left (show 1 ≤ a by omega) hc
    rw [mul_one] at hpos
    omega

theorem refineDirection_signs (m d : D.X →ₗ[ℤ] ℤ) (a : D.I) :
    let α := D.datum.root a
    (refineDirection D m d α = 0 ↔ m α = 0 ∧ d α = 0) ∧
    (0 ≤ refineDirection D m d α ↔ 0 < m α ∨ (m α = 0 ∧ 0 ≤ d α)) := by
  exact signed_sum (rootMultiplier_gt d a)

namespace Inherited.Parabolic

variable [Finite k] {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} {v₀ : ToralPoint D ℚ} {W : Words I}
  {Y : Inherited t S W v₀ e P} (J : Y.Parabolic T q)

include J in
omit [FiniteDimensional ℝ V] in
/-- Recover both root sets of a parabolic from a single invariant form. -/
theorem exists_signed_direction :
    ∃ m : D.X →ₗ[ℤ] ℤ, (∀ τ χ, m (t.weight τ χ) = m χ) ∧
      (∀ a : R, a.val ∈ T ↔ m (D.datum.root a) = 0) ∧
      (∀ a : R, a.val ∈ q ↔ 0 ≤ m (D.datum.root a)) := by
  classical
  obtain ⟨ψ, m, hm, hp, hc⟩ := J.restricts.exists_direction J.Q
  refine ⟨m, hm.weight_transport Y.realizes, fun a =>
    (J.restricts.pairing_eq_zero_iff hm hc a).symm, fun a => ?_⟩
  have := J.affineQ
  let δ : R → SeparableClosure F := fun b => if b = a then 1 else 0
  have he := (J.lie 0 δ).symm.trans (hm.mem_range_iff_of_parabolic hp 0 δ)
  constructor
  · intro hq
    by_contra! hn
    have h0 := he.mp (fun b hb => by
      have hba : b ≠ a := fun h => hb (h ▸ hq)
      exact ite_eq_right hba) a hn
    simp [δ] at h0
  · intro hn
    by_contra hq
    have h0 := he.mpr (fun b hb => by
      have hba : b ≠ a := fun h => (not_lt_of_ge hn) (h ▸ hb)
      exact ite_eq_right hba) a hq
    simp [δ] at h0

include J in
/-- An integral representative of the signs on the Levi suffices to
prescribe the two root sets of a face in the ambient group. -/
theorem exists_faceDirection (h : t.flat e ∅)
    (d : D.X →ₗ[ℤ] ℤ) (hd : ∀ τ χ, d (t.weight τ χ) = d χ)
    (hzero : ∀ a ∈ T, d (D.datum.root a) = 0 ↔ ⟪t.rootVector e a, h⟫ = 0)
    (hpos : ∀ a ∈ T, 0 ≤ d (D.datum.root a) ↔ 0 ≤ ⟪t.rootVector e a, h⟫) :
    ∃ m : D.X →ₗ[ℤ] ℤ, (∀ τ χ, m (t.weight τ χ) = m χ) ∧
      (∀ a : R, a.val ∈ faceLevi t e T h ↔ m (D.datum.root a) = 0) ∧
      (∀ a : R, a.val ∈ faceRoots t e T q h ↔ 0 ≤ m (D.datum.root a)) := by
  obtain ⟨m, hm, hT, hq⟩ := J.exists_signed_direction
  refine ⟨refineDirection D m d, ?_, ?_, ?_⟩
  · intro τ χ
    simp only [refineDirection, LinearMap.add_apply, LinearMap.smul_apply, hm, hd]
  · intro a
    rw [(refineDirection_signs m d a.val).1, ← hT a]
    exact and_congr_right fun ha => (hzero a.val ha).symm
  · intro a
    rw [(refineDirection_signs m d a.val).2, ← hT a]
    refine or_congr ?_ (and_congr_right fun ha => (hpos a.val ha).symm)
    change a.val ∈ q ∧ a.val ∉ T ↔ _
    rw [hq, hT]
    omega

end Inherited.Parabolic
end Langlands.Endoscopy.Weighted.Facet
