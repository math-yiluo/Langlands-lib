import Langlands.Endoscopy.LieGlobal.ChamberIntegrability
import Langlands.Endoscopy.LieGlobal.LieThetaProof
import Langlands.Global.AdelicFiniteVolumeProof

/-! # Uniform domination from simple-root coverage and finite volume -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme Automorphic.CuspidalWhittaker
  Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic

universe u v

variable {Δ : Type v} [Fintype Δ] {n : ℕ} {k : Type u} [Field k]

private theorem lower_root_bound {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {h : Δ → ℝ} (hh : ∀ α, -B ≤ h α)
    {m : Δ → ℕ} (hm : ∑ α, m α ≤ D) {α : Δ} (ha : 0 < m α) :
    h α ≤ rootLog m h + D * B := by
  have hnon (β : Δ) : 0 ≤ h β + B := by linarith [hh β]
  have h1 : (1 : ℝ) ≤ m α := by exact_mod_cast ha
  calc
    h α ≤ h α + B := le_add_of_nonneg_right hB
    _ ≤ (m α : ℝ) * (h α + B) := le_mul_of_one_le_left (hnon α) h1
    _ ≤ ∑ β, (m β : ℝ) * (h β + B) :=
      Finset.single_le_sum (f := fun β => (m β : ℝ) * (h β + B))
        (fun β _ => mul_nonneg (Nat.cast_nonneg _) (hnon β)) (Finset.mem_univ α)
    _ = rootLog m h + (∑ β, (m β : ℝ)) * B := by
      simp only [rootLog, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hB)

private theorem upper_root_bound {D : ℕ} {U : ℝ} (hU : 0 ≤ U)
    {h : Δ → ℝ} (hh : ∀ α, |h α| ≤ U) {m : Δ → ℕ} (hm : ∑ α, m α ≤ D) :
    |rootLog m h| ≤ D * U := by
  calc
    _ ≤ ∑ α, |(m α : ℝ) * h α| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α, (m α : ℝ) * U := by
      refine Finset.sum_le_sum fun α _ => ?_
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (hh α) (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hU

private theorem active_weights {D : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {m : Fin n → Δ → ℕ} (hm : ∀ i, ∑ α, m i α ≤ D)
    {h : Δ → ℝ} (hh : ∀ α, -B ≤ h α) {x : Fin n → ℝ}
    (hx : ∀ i, x i = rootLog (m i) h ∨ x i = -rootLog (m i) h)
    {C : Matrix (Fin 1) (Fin n) k}
    (hc : ∀ α, ∃ i, C 0 i ≠ 0 ∧ 0 < m i α ∧ x i = rootLog (m i) h) :
    controlledWeights (Real.exp (D * (D * B + B))) D x C := by
  intro i hi
  let S := Finset.univ.filter (fun j => C 0 j ≠ 0)
  obtain ⟨j, hj, hmax⟩ := S.exists_max_image x ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
  refine ⟨j, (Finset.mem_filter.mp hj).2, ?_⟩
  have h0 := le_max_left (0 : ℝ) (x j)
  have hu (α : Δ) : |h α| ≤ max 0 (x j) + (D * B + B) := by
    obtain ⟨l, hl, ha, hxl⟩ := hc α
    have hlow := lower_root_bound hB hh (hm l) ha
    have hlx := hmax l (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl⟩)
    have hDB : 0 ≤ (D : ℝ) * B := by positivity
    apply abs_le.mpr
    constructor <;> linarith [hh α, le_max_right (0 : ℝ) (x j)]
  have hr := upper_root_bound (by positivity) hu (hm i)
  have hi' : -x i ≤ D * (max 0 (x j) + (D * B + B)) := by
    rcases hx i with e | e <;> rw [e] <;> linarith [abs_le.mp hr]
  calc
    _ ≤ Real.exp (D * (max 0 (x j) + (D * B + B))) := Real.exp_le_exp.mpr hi'
    _ = Real.exp (D * (D * B + B)) * Real.exp (max 0 (x j)) ^ D := by
      rw [mul_add, Real.exp_add, Real.exp_nat_mul, mul_comm]
    _ ≤ _ := by
      have hExp : Real.exp (max 0 (x j)) ≤ 1 + Real.exp (x j) := by
        rcases le_total 0 (x j) with h | h
        · rw [max_eq_right h]; exact le_add_of_nonneg_left zero_le_one
        · rw [max_eq_left h, Real.exp_zero]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      gcongr

variable [NumberField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

private theorem uniform_bound (c : Lie.FiniteCoordinates G n)
    {f : Additive (lieKernel G (Adeles k)) → ℂ} (hf : IsLieSchwartz c f)
    (m : Fin n → Δ → ℕ) (hcover : HasRootChamberCover c f m) :
    ∃ M : ℝ, ∀ z, lieThetaAbs f z ≤ M := by
  let : CompactSpace (AdeleQuotient k) := compactSpace_adeleQuotient k
  obtain ⟨B, Q, hB, hQ, hcover⟩ := hcover
  let D := ∑ i, ∑ α, m i α
  have hm (i : Fin n) : ∑ α, m i α ≤ D :=
    Finset.single_le_sum (f := fun i => ∑ α, m i α) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  let Ψ := fun y => f ((lieRow c (.of k (Adeles k))).symm y)
  have hdom := (schwartzBruhat_properties k n (Φ := Ψ) hf).2.2
  obtain ⟨b, hb, _, h⟩ := chamberMajorant hdom hQ (Real.exp (D * (D * B + B)))
    (Real.exp_pos _).le D
  let e := lieRow c (.of k k)
  refine ⟨∑' C, b C, fun z => ?_⟩
  obtain ⟨g, a, x, q, rfl, hq, had, ha, hx, hact⟩ := hcover z
  have hs := ((lieThetaDescent c hf).2.2 g).2
  rw [← hs.tsum_eq, ← e.tsum_eq b]
  apply hs.summable.tsum_le_tsum _ (hb.comp_injective e.injective)
  intro X
  have ht : Ψ (chamberRow x q (e X)) = conjugateValue g.val⁻¹ f X := by
    unfold chamberRow e
    rw [← had, ← lieRow_adjoint]
    simp only [Ψ, Equiv.symm_apply_apply, conjugateValue]
  rw [← ht]
  exact h x q hq (e X) fun hne => active_weights hB hm ha hx (hact X (ht ▸ hne))

/-- The uniform bound and finite volume suffice for both integrals. -/
theorem chamberIntegrability : ChamberIntegrabilityStatement.{u, v} := by
  intro k _ _ G _ _ hG n c f hf Δ _ m hcover
  let : IsFiniteMeasure (normOneRationalQuotientHaarMeasure k G) :=
    connectedReductiveFiniteVolume k G hG
  obtain ⟨M, hM⟩ := uniform_bound c hf m hcover
  obtain ⟨hc, hc', hs⟩ := lieThetaDescent c hf
  have hle (z : NormOneRationalQuotient k G) : ‖lieTheta f z‖ ≤ lieThetaAbs f z := by
    obtain ⟨h, h'⟩ := hs z.out
    have hz : LeftCosetSpace.mk (rationalNormOneSubgroup k G) z.out = z := Quotient.out_eq z
    rw [hz] at h h'
    rw [← h.tsum_eq, ← h'.tsum_eq]
    exact norm_tsum_le_tsum_norm h'.summable
  refine ⟨⟨M, hM⟩, Integrable.of_bound hc'.aestronglyMeasurable M ?_,
    Integrable.of_bound hc.aestronglyMeasurable M ?_⟩
  · refine Filter.Eventually.of_forall fun z => ?_
    rw [Real.norm_of_nonneg ((norm_nonneg _).trans (hle z))]
    exact hM z
  · exact Filter.Eventually.of_forall fun z => (hle z).trans (hM z)

end Langlands.Endoscopy.LieGlobal
