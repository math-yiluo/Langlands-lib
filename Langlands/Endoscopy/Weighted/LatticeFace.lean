import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.DedekindDomain.PID

/-! # Lattice points in the faces cut out by integral functionals -/

noncomputable section
open TensorProduct Filter Topology
open scoped RealInnerProductSpace

namespace Langlands.Endoscopy.Weighted

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Type*} [AddCommGroup L]

/-- Let `w : L → E` be an additive map and `Z` a finite set of vectors whose inner products with
`w` are integers. A point of the real span of `w(L)` orthogonal to `Z` is in the real span of
the image of the lattice points `ν` with `w(ν)` orthogonal to `Z`. -/
theorem mem_span_image_of_inner_eq_zero (w : L →+ E) {Z : Finset E}
    (hZ : ∀ α ∈ Z, ∃ φ : L →+ ℤ, ∀ ν, ⟪α, w ν⟫ = φ ν)
    {h : E} (hh : h ∈ Submodule.span ℝ (Set.range w)) (h0 : ∀ α ∈ Z, ⟪α, h⟫ = 0) :
    h ∈ Submodule.span ℝ (w '' {ν | ∀ α ∈ Z, ⟪α, w ν⟫ = 0}) := by
  classical
  choose φ hφ using hZ
  let Φ : L →ₗ[ℤ] (Z → ℤ) :=
    { toFun := fun ν α => φ α.1 α.2 ν
      map_add' := fun ν ν' => funext fun α => map_add _ _ _
      map_smul' := fun n ν => funext fun α => by simp }
  let W : ℝ ⊗[ℤ] L →ₗ[ℝ] E := w.toIntLinearMap.liftBaseChange ℝ
  have hW : ∀ (r : ℝ) (ν : L), W (r ⊗ₜ ν) = r • w ν := fun r ν => rfl
  obtain ⟨t, rfl⟩ : ∃ t, W t = h := by
    have hle : Submodule.span ℝ (Set.range w) ≤ LinearMap.range W := by
      rw [Submodule.span_le]
      rintro _ ⟨ν, rfl⟩
      exact ⟨1 ⊗ₜ ν, by rw [hW, one_smul]⟩
    exact hle hh
  let ψ := TensorProduct.piScalarRight ℤ ℝ ℝ Z
  have hψ : ∀ s, ψ (Φ.lTensor ℝ s) = fun α : Z => ⟪(α : E), W s⟫ := by
    intro s
    induction s using TensorProduct.inductionOn with
    | tmul r ν =>
      funext α
      simp only [ψ, piScalarRight_apply, LinearMap.lTensor_tmul, piScalarRightHom_tmul, hW,
        real_inner_smul_right, hφ α.1 α.2]
      simp [Φ, mul_comm]
    | add x y hx hy =>
      funext α
      rw [map_add, map_add, Pi.add_apply, hx, hy, map_add, inner_add_right]
  have hker : Φ.lTensor ℝ t = 0 := by
    apply ψ.injective
    rw [hψ, map_zero]
    funext α
    exact h0 α.1 α.2
  obtain ⟨s, rfl⟩ :=
    (Module.Flat.lTensor_exact ℝ (LinearMap.exact_subtype_ker_map Φ) t).mp hker
  clear hker hh h0
  induction s using TensorProduct.inductionOn with
  | tmul r k =>
    rw [LinearMap.lTensor_tmul, hW]
    refine Submodule.smul_mem _ r (Submodule.subset_span ⟨k.1, fun α hα => ?_, rfl⟩)
    have hk : Φ k.1 ⟨α, hα⟩ = 0 := congrFun (LinearMap.mem_ker.mp k.2) ⟨α, hα⟩
    rw [hφ α hα]
    exact_mod_cast hk
  | add x y hx hy =>
    rw [map_add, map_add]
    exact add_mem hx hy

/-- **Rounding.** A point `h` of the real span of the image of a subgroup `K` under an additive
map `w : L → E` is approximated, up to a positive multiple, by the image of a point of `K`:
on a finite set of vectors, the inner products that are positive (negative) at `h` stay
positive (negative). -/
theorem exists_mem_sign_of_mem_span (w : L →+ E) (K : AddSubgroup L) {h : E}
    (hh : h ∈ Submodule.span ℝ (w '' K)) (R : Finset E) :
    ∃ ν ∈ K, ∀ α ∈ R, (0 < ⟪α, h⟫ → 0 < ⟪α, w ν⟫) ∧ (⟪α, h⟫ < 0 → ⟪α, w ν⟫ < 0) := by
  classical
  rw [Set.image_eq_range] at hh
  set v : K → E := fun k => w k with hv
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hh
  set s := c.support
  let Φ : (s → ℝ) → E := fun t => ∑ k : s, t k • v k
  have hΦ : Continuous Φ :=
    continuous_finsetSum _ fun k _ => (continuous_apply k).smul continuous_const
  let c' : s → ℝ := fun k => c k
  have hΦc : Φ c' = h := by
    rw [← hc, Finsupp.sum]
    exact (Finset.sum_coe_sort s (fun k => c k • v k))
  have hev : ∀ᶠ t in 𝓝 c', ∀ α ∈ R,
      (0 < ⟪α, h⟫ → 0 < ⟪α, Φ t⟫) ∧ (⟪α, h⟫ < 0 → ⟪α, Φ t⟫ < 0) := by
    rw [Filter.eventually_all_finset]
    intro α _
    have ht : Tendsto (fun t => ⟪α, Φ t⟫) (𝓝 c') (𝓝 ⟪α, h⟫) := by
      rw [← hΦc]
      exact (continuous_const.inner hΦ).tendsto c'
    refine Filter.Eventually.and ?_ ?_
    · by_cases hp : 0 < ⟪α, h⟫
      · filter_upwards [ht.eventually (lt_mem_nhds hp)] with t ht' using fun _ => ht'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hp
    · by_cases hp : ⟪α, h⟫ < 0
      · filter_upwards [ht.eventually (gt_mem_nhds hp)] with t ht' using fun _ => ht'
      · exact Filter.Eventually.of_forall fun _ h' => absurd h' hp
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  obtain ⟨D, hD⟩ := exists_nat_gt (1 / ε)
  have hDpos : (0 : ℝ) < D := lt_trans (one_div_pos.mpr hε) hD
  let n : s → ℤ := fun k => ⌊(D : ℝ) * c k⌋
  let t : s → ℝ := fun k => (n k : ℝ) / D
  have hdist : dist t c' < ε := by
    rw [dist_pi_lt_iff hε]
    intro k
    have h1 : (n k : ℝ) ≤ D * c k := Int.floor_le _
    have h2 : (D : ℝ) * c k < n k + 1 := Int.lt_floor_add_one _
    have h3 : 1 / (D : ℝ) < ε := by
      rw [div_lt_iff₀ hDpos]
      rw [div_lt_iff₀ hε] at hD
      linarith
    rw [Real.dist_eq, abs_sub_lt_iff]
    constructor
    · have : (n k : ℝ) / D ≤ c k := by rw [div_le_iff₀ hDpos]; linarith
      show (n k : ℝ) / D - c k < ε
      linarith
    · have : c k - (n k : ℝ) / D < 1 / D := by
        rw [sub_lt_iff_lt_add, ← add_div, lt_div_iff₀ hDpos]
        linarith
      show c k - (n k : ℝ) / D < ε
      linarith
  have hsign := hball hdist
  let ν : L := ∑ k : s, n k • ((k : K) : L)
  have hνK : ν ∈ K := K.sum_mem fun k _ => K.zsmul_mem (k : K).2 _
  have hν : w ν = (D : ℝ) • Φ t := by
    simp only [ν, map_sum, map_zsmul, Φ, t, hv, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℝ, mul_div_cancel₀ _ hDpos.ne']
  refine ⟨ν, hνK, fun α hα => ?_⟩
  rw [hν, real_inner_smul_right]
  exact ⟨fun hp => mul_pos hDpos ((hsign α hα).1 hp),
    fun hp => mul_neg_of_pos_of_neg hDpos ((hsign α hα).2 hp)⟩

/-- A point `h` of the real span of `w(L)` orthogonal to a finite set `Z` of vectors with
integral inner products on `w(L)` is approximated, up to a positive multiple, by a lattice point
`w(ν)` orthogonal to `Z`, with the same signs as `h` on the vectors of `R` not orthogonal to
`h`. -/
theorem exists_sign_of_inner_eq_zero (w : L →+ E) {Z : Finset E}
    (hZ : ∀ α ∈ Z, ∃ φ : L →+ ℤ, ∀ ν, ⟪α, w ν⟫ = φ ν)
    {h : E} (hh : h ∈ Submodule.span ℝ (Set.range w)) (h0 : ∀ α ∈ Z, ⟪α, h⟫ = 0)
    (R : Finset E) :
    ∃ ν, (∀ α ∈ Z, ⟪α, w ν⟫ = 0) ∧
      ∀ α ∈ R, (0 < ⟪α, h⟫ → 0 < ⟪α, w ν⟫) ∧ (⟪α, h⟫ < 0 → ⟪α, w ν⟫ < 0) := by
  let K : AddSubgroup L :=
    { carrier := {ν | ∀ α ∈ Z, ⟪α, w ν⟫ = 0}
      add_mem' := fun {a b} ha hb α hα => by
        rw [map_add, inner_add_right, ha α hα, hb α hα, add_zero]
      zero_mem' := fun α _ => by rw [map_zero, inner_zero_right]
      neg_mem' := fun {a} ha α hα => by rw [map_neg, inner_neg_right, ha α hα, neg_zero] }
  obtain ⟨ν, hν, hs⟩ := exists_mem_sign_of_mem_span w K
    (mem_span_image_of_inner_eq_zero w hZ hh h0) R
  exact ⟨ν, hν, hs⟩

end Langlands.Endoscopy.Weighted
