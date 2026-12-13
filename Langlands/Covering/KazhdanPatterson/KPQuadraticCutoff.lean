import Langlands.Covering.KazhdanPatterson.KPQuadraticGauss
import Langlands.Covering.KazhdanPatterson.KPRegularizedIntegral
import Langlands.Covering.KazhdanPatterson.KPTameShellCutoff

noncomputable section

namespace Langlands.KazhdanPatterson.Quadratic

open MeasureTheory HarmonicAnalysis

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "abv" => LocalField.residueNormalizedAbsoluteValue F

private def ball (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {R : ℝ} (hR : 0 < R) : AddSubgroup F where
  carrier := {x : F | LocalField.residueNormalizedAbsoluteValue F x ≤ R}
  zero_mem' := by simpa using hR.le
  neg_mem' := by intro x hx; simpa using hx
  add_mem' {x y} hx hy := (LocalField.residueNormalizedAbsoluteValue_add_le_max F x y).trans
    (max_le hx hy)

private theorem ball_open {R : ℝ} (hR : 0 < R) : IsOpen (ball F hR : Set F) := by
  apply AddSubgroup.isOpen_of_mem_nhds (g := 0)
  have h : IsOpen {x : F | abv x < R} := isOpen_lt continuous_residueAbs continuous_const
  exact Filter.mem_of_superset (h.mem_nhds (by simpa using hR)) (fun x hx => (show abv x < R from hx).le)

private theorem ball_preimage {R : ℝ} (hR : 0 < R) (a : Fˣ) :
    ∃ L : AddSubgroup F, IsCompact (L : Set F) ∧ IsOpen (L : Set F) ∧
      ∀ y : F, y ∈ L ↔ a * y ^ 2 ∈ ball F hR := by
  have ha := (abv).pos a.ne_zero
  have h := Real.sqrt_pos.mpr (div_pos hR ha)
  refine ⟨ball F h, isCompact_residueAbsBall _, ball_open h, fun y => ?_⟩
  change abv y ≤ Real.sqrt (R / abv (a : F)) ↔ abv (a * y ^ 2) ≤ R
  rw [map_mul, map_pow, Real.le_sqrt ((abv).nonneg y) (div_pos hR ha).le, le_div_iff₀ ha, mul_comm]

variable [MeasurableSpace F] [BorelSpace F] [CharZero F] [Fintype (Classes F)]

set_option maxHeartbeats 800000 in
theorem cutoff (ψ : UnitaryAdditiveCharacter F) (μ : Measure F) [μ.IsAddHaarMeasure]
    (hnull : μ {0} = 0) (G : Fˣ → ℂ) (d : ℂ)
    (hG : ∀ a : Fˣ, ∃ K : Set F, IsCompact K ∧ ∀ L : AddSubgroup F, IsCompact (L : Set F) →
        IsOpen (L : Set F) → K ⊆ L → (∫ x in (L : Set F), ψ.complex (a * x ^ 2) ∂μ) = d * G a) :
    ∃ c : ℂ, ∀ B : Set F, IsCompact B → ∃ S : AddSubgroup F, IsCompact (S : Set F) ∧
      IsOpen (S : Set F) ∧ B ⊆ S ∧ ∀ (f : F → ℂ) (l : Fˣ → ℂ),
        (∀ t : Fˣ, (abv (t : F) : ℂ) * f t = l t) →
        (∀ y t : Fˣ, l (y ^ 2 * t) = (abv (y : F) : ℂ)⁻¹ * l t) →
        (∫ t, (invCutoff S).indicator (fun x => ψ.complex x⁻¹ * f x) t ∂μ) =
          c * ∑ q : Classes F, G (rep q) * l (rep q)⁻¹ := by
  classical
  obtain ⟨c, hc⟩ := square_integral μ hnull
  refine ⟨c * d, fun B hB => ?_⟩
  choose K hK hstable using hG
  let p (q : Classes F) (x : F) := (rep q : F) * x ^ 2
  have hp (q : Classes F) : Continuous (p q) := by unfold p; fun_prop
  have hcomp := hB.union (isCompact_iUnion (fun q => (hK (rep q)).image (hp q)))
  obtain ⟨R, hR⟩ := (hcomp.image continuous_residueAbs).bddAbove
  have hpos : 0 < max 1 R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let S := ball F hpos
  have hs : B ∪ (⋃ q, p q '' K (rep q)) ⊆ (S : Set F) := fun x hx =>
    (hR ⟨x, hx, rfl⟩).trans (le_max_right _ _)
  refine ⟨S, isCompact_residueAbsBall _, ball_open hpos, Set.subset_union_left.trans hs,
    fun f l hf hl => ?_⟩
  choose L hLc hLo hL using fun q : Classes F => ball_preimage hpos (rep q)
  have hsub (q : Classes F) : K (rep q) ⊆ (L q : Set F) := fun y hy =>
    (hL q y).mpr (hs (Or.inr (Set.mem_iUnion.mpr ⟨q, y, hy, rfl⟩)))
  let g (q : Classes F) := (L q : Set F).indicator (fun y => ψ.complex (p q y) * l (rep q)⁻¹)
  have hg (q : Classes F) : Continuous (fun y => ψ.complex (p q y) * l (rep q)⁻¹) :=
    (ψ.continuous_complex.comp (hp q)).mul continuous_const
  have hg' (q : Classes F) : Continuous (g q) :=
    IsClopen.continuous_indicator ⟨(hLc q).isClosed, hLo q⟩ (hg q)
  have hi (q : Classes F) : Integrable (g q) μ :=
    ((hg q).continuousOn.integrableOn_compact (hLc q)).integrable_indicator (hLo q).measurableSet
  have hval (q : Classes F) : (∫ y, g q y ∂μ) = d * (G (rep q) * l (rep q)⁻¹) := by
    unfold g p
    rw [integral_indicator (hLo q).measurableSet, integral_mul_const,
      hstable _ _ (hLc q) (hLo q) (hsub q), mul_assoc]
  rw [hc _ g (fun q => (Complex.continuous_ofReal.comp
    (continuous_residueAbs.comp Units.continuous_val)).mul ((hg' q).comp Units.continuous_val)) hi]
  · simp_rw [hval]
    rw [← Finset.mul_sum, mul_assoc]
  intro q y
  have hy : (param q y : F)⁻¹ = p q y := by
    rw [param, Units.val_inv_eq_inv_val, inv_inv, Units.val_mul, Units.val_pow_eq_pow_val]
  have hm : (param q y : F) ∈ invCutoff S ↔ (y : F) ∈ L q := by
    rw [mem_invCutoff, and_iff_right (param q y).ne_zero, hy, hL]
  unfold g
  by_cases h : (y : F) ∈ L q
  · rw [Set.indicator_of_mem (hm.mpr h), Set.indicator_of_mem h, hy, mul_left_comm, hf]
    have he : param q y = y⁻¹ ^ 2 * (rep q)⁻¹ := by rw [param, mul_inv_rev, inv_pow]
    rw [he, hl, Units.val_inv_eq_inv_val, map_inv₀, Complex.ofReal_inv, inv_inv]
    ring
  · rw [Set.indicator_of_notMem (mt hm.mp h), Set.indicator_of_notMem h, mul_zero, mul_zero]

end Langlands.KazhdanPatterson.Quadratic
