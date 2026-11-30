import Langlands.Global.Factors.RealTwoBlockJacquetChamber

/-! # Uniform growth of the two-block section in the block exponents -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open scoped Matrix.Norms.Operator

namespace Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock

open MeasureTheory
open Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal
open RealGodement RealGodementProfiles RealIwasawa OpenCell

/-! ## Uniform growth on compact parameter sets -/

theorem one_le_realMatrixHeight {n : ℕ} (h : Langlands.GeneralLinear (n + 1) ℝ) :
    1 ≤ realMatrixHeight h :=
  le_trans (by norm_num) (RealPlaceRestriction.two_le_realMatrixHeight (Nat.succ_pos n) h)

/-- Locally uniform polynomial growth of a family gives uniform polynomial growth on every compact
set of parameters. -/
theorem exists_growth_of_isCompact {n : ℕ}
    {W : (Fin (n + 1) → ℂ) → Langlands.GeneralLinear (n + 1) ℝ → ℂ}
    (hW : HasLocallyUniformDerivativeGrowth (t := n) Set.univ W) {K : Set (Fin (n + 1) → ℂ)}
    (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ q ∈ K, ∀ h, ‖W q h‖ ≤ C * realMatrixHeight h ^ M := by
  have key : ∀ z : Fin (n + 1) → ℂ, ∃ δ : ℝ, 0 < δ ∧ ∃ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ q ∈ Metric.ball z δ, ∀ h, ‖W q h‖ ≤ C * realMatrixHeight h ^ M := by
    intro z
    obtain ⟨δ, hδ, M, hM⟩ := hW z (Set.mem_univ z)
    obtain ⟨C, hC, hb⟩ := hM []
    exact ⟨δ, hδ, M, C, hC, fun q hq h => hb q hq h⟩
  choose δ hδ M C hC hb using key
  obtain ⟨T, -, hcover⟩ := hK.elim_nhds_subcover (fun z => Metric.ball z (δ z))
    (fun z _ => Metric.ball_mem_nhds z (hδ z))
  refine ⟨∑ z ∈ T, C z, Finset.sum_nonneg fun z _ => hC z, ∑ z ∈ T, M z, fun q hq h => ?_⟩
  obtain ⟨z, hz, hqz⟩ := Set.mem_iUnion₂.mp (hcover hq)
  have h1 := one_le_realMatrixHeight h
  calc ‖W q h‖ ≤ C z * realMatrixHeight h ^ M z := hb z q hqz h
    _ ≤ (∑ z ∈ T, C z) * realMatrixHeight h ^ (∑ z ∈ T, M z) :=
      mul_le_mul (Finset.single_le_sum (fun z _ => hC z) hz)
        (pow_le_pow_right₀ h1 (Finset.single_le_sum (fun z _ => Nat.zero_le (M z)) hz))
        (by positivity) (Finset.sum_nonneg fun z _ => hC z)

/-- Uniform growth of a block coefficient on a compact set of exponents. -/
theorem exists_blockMap_growth {n : ℕ} (a : ℝˣ) (p : Fin (n + 1) → Fin 2)
    {ψ : Matrix.unitaryGroup (Fin (n + 1)) ℝ → ℂ} (hψ : IsCompactProfile p ψ)
    {K : Set (Fin (n + 1) → ℂ)} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ z ∈ K, ∀ h, ‖blockMap a p z ψ h‖ ≤ C * realMatrixHeight h ^ M := by
  obtain ⟨C, hC, M, hb⟩ := exists_growth_of_isCompact (canonicalJacquetFamily_properties a hψ).2.1 hK
  exact ⟨C, hC, M, fun z hz h => by rw [blockMap_eq_family a p z hψ]; exact hb z hz h⟩

theorem differentiable_blockMap {n : ℕ} (a : ℝˣ) (p : Fin (n + 1) → Fin 2)
    {ψ : Matrix.unitaryGroup (Fin (n + 1)) ℝ → ℂ} (hψ : IsCompactProfile p ψ)
    (h : Langlands.GeneralLinear (n + 1) ℝ) :
    Differentiable ℂ (fun z => blockMap a p z ψ h) := by
  have hd := (canonicalJacquetFamily_properties a hψ).2.2.1 [] h
  have hfun : (fun z => blockMap a p z ψ h) =
      fun z => RealLocalWhittaker.iteratedRightDerivative n [] (canonicalJacquetFamily a hψ z) h := by
    funext z
    rw [blockMap_eq_family a p z hψ]
    rfl
  rw [hfun]
  exact hd

variable {r t : ℕ}

local notation "G" => Langlands.GeneralLinear (r + t + 2) ℝ
local notation "UN" => Matrix.unitaryGroup (Fin (r + t + 2)) ℝ
local notation "U₁" => Matrix.unitaryGroup (Fin (r + 1)) ℝ
local notation "U₂" => Matrix.unitaryGroup (Fin (t + 1)) ℝ

variable {p₁ : Fin (r + 1) → Fin 2} {p₂ : Fin (t + 1) → Fin 2}

/-! ## The Levi coefficient as a finite sum with fixed nodes -/

/-- The Levi coefficients of all slices of an orthogonal profile are finite sums of products of
block coefficients of finitely many fixed profiles, with coefficients given by values of the
profile; the nodes and profiles depend neither on the slice nor on the exponents. -/
theorem exists_leviMap_sum {φ : UN → ℂ} (hφ : IsCompactProfile (blockCat p₁ p₂) φ) :
    ∃ (M₁ M₂ : ℕ) (n₁ : Fin M₁ → U₁) (n₂ : Fin M₂ → U₂) (e₁ : Fin M₁ → U₁ → ℂ)
      (e₂ : Fin M₂ → U₂ → ℂ), (∀ i, IsCompactProfile p₁ (e₁ i)) ∧ (∀ j, IsCompactProfile p₂ (e₂ j)) ∧
      ∀ (a : ℝˣ) (z₁ : Fin (r + 1) → ℂ) (z₂ : Fin (t + 1) → ℂ) (k : UN)
        (m₁ : Langlands.GeneralLinear (r + 1) ℝ) (m₂ : Langlands.GeneralLinear (t + 1) ℝ),
        leviMap a p₁ p₂ z₁ z₂ (profileSlice φ k) m₁ m₂ =
          ∑ i, ∑ j, φ (compactLevi (n₁ i, n₂ j) * k) * blockMap a p₁ z₁ (e₁ i) m₁ *
            blockMap a p₂ z₂ (e₂ j) m₂ := by
  -- the spaces of second and first slices
  let V₂ : Submodule ℂ (U₂ → ℂ) :=
    Submodule.span ℂ (Set.range fun q : U₁ × UN => fun κ₂ : U₂ => φ (compactLevi (q.1, κ₂) * q.2))
  let V₁ : Submodule ℂ (U₁ → ℂ) :=
    Submodule.span ℂ (Set.range fun q : U₂ × UN => fun κ₁ : U₁ => φ (compactLevi (κ₁, q.1) * q.2))
  have hfun₂ : (fun q : U₁ × UN => fun κ₂ : U₂ => φ (compactLevi (q.1, κ₂) * q.2)) =
      fun q => fun κ₂ => φ (compactLevi ((1 : U₁), κ₂) * (compactLevi (q.1, (1 : U₂)) * q.2)) := by
    funext q κ₂
    rw [← mul_assoc, ← compactLevi_mul, Prod.mk_mul_mk, one_mul, mul_one]
  have hfun₁ : (fun q : U₂ × UN => fun κ₁ : U₁ => φ (compactLevi (κ₁, q.1) * q.2)) =
      fun q => fun κ₁ => φ (compactLevi (κ₁, (1 : U₂)) * (compactLevi ((1 : U₁), q.1) * q.2)) := by
    funext q κ₁
    rw [← mul_assoc, ← compactLevi_mul, Prod.mk_mul_mk, one_mul, mul_one]
  have hV₂ : FiniteDimensional ℂ V₂ := by
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun q : U₁ × UN => fun κ₂ : U₂ => φ (compactLevi (q.1, κ₂) * q.2))))
    rw [hfun₂]
    exact finiteDimensional_slices hφ.2.1 _ _
  have hV₁ : FiniteDimensional ℂ V₁ := by
    change FiniteDimensional ℂ (Submodule.span ℂ (Set.range
      (fun q : U₂ × UN => fun κ₁ : U₁ => φ (compactLevi (κ₁, q.1) * q.2))))
    rw [hfun₁]
    exact finiteDimensional_slices hφ.2.1 _ _
  have hV₂le : V₂ ≤ compactProfiles p₂ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, rfl⟩
    exact (isLeviProfile_profileSlice hφ q.2).right q.1
  have hV₁le : V₁ ≤ compactProfiles p₁ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨q, rfl⟩
    exact (isLeviProfile_profileSlice hφ q.2).left q.1
  obtain ⟨M₂, n₂, w₂, hw₂, hrec₂⟩ :=
    Langlands.Analysis.finiteSubspaceInterpolation U₂ Unit (fun _ => V₂)
  obtain ⟨M₁, n₁, w₁, hw₁, hrec₁⟩ :=
    Langlands.Analysis.finiteSubspaceInterpolation U₁ Unit (fun _ => V₁)
  have hsup₂ : (⨆ _ : Unit, V₂) = V₂ := iSup_const
  have hsup₁ : (⨆ _ : Unit, V₁) = V₁ := iSup_const
  have hdec₂ : ∀ (κ₁ : U₁) (k : UN) (κ₂ : U₂), φ (compactLevi (κ₁, κ₂) * k) =
      ∑ j, w₂ () j κ₂ * φ (compactLevi (κ₁, n₂ j) * k) := by
    intro κ₁ k κ₂
    have h := hrec₂ (fun κ₂ => φ (compactLevi (κ₁, κ₂) * k))
      (by rw [hsup₂]; exact Submodule.subset_span ⟨(κ₁, k), rfl⟩) κ₂
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h
  have hdec₁ : ∀ (κ₂ : U₂) (k : UN) (κ₁ : U₁), φ (compactLevi (κ₁, κ₂) * k) =
      ∑ i, w₁ () i κ₁ * φ (compactLevi (n₁ i, κ₂) * k) := by
    intro κ₂ k κ₁
    have h := hrec₁ (fun κ₁ => φ (compactLevi (κ₁, κ₂) * k))
      (by rw [hsup₁]; exact Submodule.subset_span ⟨(κ₂, k), rfl⟩) κ₁
    simpa only [Finset.univ_unique, Finset.sum_singleton] using h
  have he₂ : ∀ j, IsCompactProfile p₂ (w₂ () j) := fun j => hV₂le (hw₂ () j)
  have he₁ : ∀ i, IsCompactProfile p₁ (w₁ () i) := fun i => hV₁le (hw₁ () i)
  refine ⟨M₁, M₂, n₁, n₂, w₁ (), w₂ (), he₁, he₂, fun a z₁ z₂ k m₁ m₂ => ?_⟩
  -- the inner coefficient
  have hin : ∀ κ₁ : U₁, blockMap a p₂ z₂ (fun κ₂ => profileSlice φ k (κ₁, κ₂)) m₂ =
      ∑ j, φ (compactLevi (κ₁, n₂ j) * k) * blockMap a p₂ z₂ (w₂ () j) m₂ := by
    intro κ₁
    have hf : (fun κ₂ => profileSlice φ k (κ₁, κ₂)) =
        ∑ j ∈ Finset.univ, φ (compactLevi (κ₁, n₂ j) * k) • w₂ () j := by
      funext κ₂
      rw [Finset.sum_apply]
      simp only [profileSlice, Pi.smul_apply, smul_eq_mul]
      rw [hdec₂ κ₁ k κ₂]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hf, blockMap_sum a p₂ z₂ _ _ _ he₂, Finset.sum_apply]
    rfl
  -- the outer coefficient
  have hslice : ∀ j, (fun κ₁ : U₁ => φ (compactLevi (κ₁, n₂ j) * k)) =
      ∑ i ∈ Finset.univ, φ (compactLevi (n₁ i, n₂ j) * k) • w₁ () i := by
    intro j
    funext κ₁
    rw [Finset.sum_apply, hdec₁ (n₂ j) k κ₁]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hout : (fun κ₁ => blockMap a p₂ z₂ (fun κ₂ => profileSlice φ k (κ₁, κ₂)) m₂) =
      ∑ j ∈ Finset.univ, blockMap a p₂ z₂ (w₂ () j) m₂ • fun κ₁ => φ (compactLevi (κ₁, n₂ j) * k) := by
    funext κ₁
    rw [hin κ₁, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have hleft : ∀ j, IsCompactProfile p₁ (fun κ₁ : U₁ => φ (compactLevi (κ₁, n₂ j) * k)) :=
    fun j => (isLeviProfile_profileSlice hφ k).left (n₂ j)
  have hblock : ∀ j, blockMap a p₁ z₁ (fun κ₁ : U₁ => φ (compactLevi (κ₁, n₂ j) * k)) m₁ =
      ∑ i, φ (compactLevi (n₁ i, n₂ j) * k) * blockMap a p₁ z₁ (w₁ () i) m₁ := by
    intro j
    rw [hslice j, blockMap_sum a p₁ z₁ _ _ _ he₁, Finset.sum_apply]
    rfl
  unfold leviMap
  rw [hout, blockMap_sum a p₁ z₁ _ _ _ hleft, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul, hblock, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-! ## Uniform growth of the section -/

theorem exists_norm_le_of_isCompactProfile {n : ℕ} {p : Fin n → Fin 2}
    {φ : Matrix.unitaryGroup (Fin n) ℝ → ℂ} (hφ : IsCompactProfile p φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖φ k‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_range hφ.1).isBounded.exists_norm_le
  exact ⟨max C 0, le_max_right _ _, fun k => (hC _ ⟨k, rfl⟩).trans (le_max_left _ _)⟩

/-- On compact sets of block exponents the two-block section is bounded by the half modulus of its
Levi part times a fixed power of the matrix height. -/
theorem exists_twoBlockSection_bound (a : ℝˣ) {φ : UN → ℂ}
    (hφ : IsCompactProfile (blockCat p₁ p₂) φ) {K₁ : Set (Fin (r + 1) → ℂ)}
    {K₂ : Set (Fin (t + 1) → ℂ)} (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ M : ℕ, ∀ ζ₁ ∈ K₁, ∀ ζ₂ ∈ K₂, ∀ g : G,
      ‖twoBlockSection a p₁ p₂ ζ₁ ζ₂ φ g‖ ≤
        C * Real.sqrt (leviModulus ℝ r t (leviOf g)) * realMatrixHeight g ^ M := by
  obtain ⟨M₁, M₂, n₁, n₂, e₁, e₂, he₁, he₂, hsum⟩ := exists_leviMap_sum hφ
  choose C₁ hC₁ N₁ hb₁ using fun i => exists_blockMap_growth a p₁ (he₁ i) hK₁
  choose C₂ hC₂ N₂ hb₂ using fun j => exists_blockMap_growth a p₂ (he₂ j) hK₂
  obtain ⟨Cφ, hCφ0, hCφ⟩ := exists_norm_le_of_isCompactProfile hφ
  set A := ∑ i, C₁ i
  set B := ∑ j, C₂ j
  set P₁ := ∑ i, N₁ i
  set P₂ := ∑ j, N₂ j
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ => hC₁ i
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ => hC₂ j
  refine ⟨(M₁ : ℝ) * M₂ * Cφ * A * B, by positivity, P₁ + P₂, fun ζ₁ hζ₁ ζ₂ hζ₂ g => ?_⟩
  set H := realMatrixHeight g
  have hH1 : 1 ≤ H := one_le_realMatrixHeight (n := r + t + 1) g
  have hm₁ : 1 ≤ realMatrixHeight (levi₁Of g) := one_le_realMatrixHeight _
  have hm₂ : 1 ≤ realMatrixHeight (levi₂Of g) := one_le_realMatrixHeight _
  have hle₁ : realMatrixHeight (levi₁Of g) ≤ H := realMatrixHeight_leviOf_le g (0 : Fin 2)
  have hle₂ : realMatrixHeight (levi₂Of g) ≤ H := realMatrixHeight_leviOf_le g (1 : Fin 2)
  have hbd₁ : ∀ i, ‖blockMap a p₁ ζ₁ (e₁ i) (levi₁Of g)‖ ≤ A * H ^ P₁ := by
    intro i
    calc ‖blockMap a p₁ ζ₁ (e₁ i) (levi₁Of g)‖ ≤ C₁ i * realMatrixHeight (levi₁Of g) ^ N₁ i :=
          hb₁ i ζ₁ hζ₁ _
      _ ≤ A * H ^ P₁ := by
        apply mul_le_mul (Finset.single_le_sum (fun i _ => hC₁ i) (Finset.mem_univ i)) _
          (by positivity) hA
        calc realMatrixHeight (levi₁Of g) ^ N₁ i ≤ realMatrixHeight (levi₁Of g) ^ P₁ :=
              pow_le_pow_right₀ hm₁ (Finset.single_le_sum (fun i _ => Nat.zero_le (N₁ i))
                (Finset.mem_univ i))
          _ ≤ H ^ P₁ := pow_le_pow_left₀ (by linarith) hle₁ _
  have hbd₂ : ∀ j, ‖blockMap a p₂ ζ₂ (e₂ j) (levi₂Of g)‖ ≤ B * H ^ P₂ := by
    intro j
    calc ‖blockMap a p₂ ζ₂ (e₂ j) (levi₂Of g)‖ ≤ C₂ j * realMatrixHeight (levi₂Of g) ^ N₂ j :=
          hb₂ j ζ₂ hζ₂ _
      _ ≤ B * H ^ P₂ := by
        apply mul_le_mul (Finset.single_le_sum (fun j _ => hC₂ j) (Finset.mem_univ j)) _
          (by positivity) hB
        calc realMatrixHeight (levi₂Of g) ^ N₂ j ≤ realMatrixHeight (levi₂Of g) ^ P₂ :=
              pow_le_pow_right₀ hm₂ (Finset.single_le_sum (fun j _ => Nat.zero_le (N₂ j))
                (Finset.mem_univ j))
          _ ≤ H ^ P₂ := pow_le_pow_left₀ (by linarith) hle₂ _
  have hΛ : ‖∑ i, ∑ j, φ (compactLevi (n₁ i, n₂ j) * kpartU g) *
      blockMap a p₁ ζ₁ (e₁ i) (levi₁Of g) * blockMap a p₂ ζ₂ (e₂ j) (levi₂Of g)‖ ≤
      (M₁ : ℝ) * M₂ * Cφ * A * B * H ^ (P₁ + P₂) := by
    calc _ ≤ ∑ i, ∑ j, ‖φ (compactLevi (n₁ i, n₂ j) * kpartU g) *
          blockMap a p₁ ζ₁ (e₁ i) (levi₁Of g) * blockMap a p₂ ζ₂ (e₂ j) (levi₂Of g)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
      _ ≤ ∑ _i : Fin M₁, ∑ _j : Fin M₂, Cφ * (A * H ^ P₁) * (B * H ^ P₂) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_mul]
          exact mul_le_mul (mul_le_mul (hCφ _) (hbd₁ i) (norm_nonneg _) hCφ0) (hbd₂ j)
            (norm_nonneg _) (by positivity)
      _ = (M₁ : ℝ) * M₂ * Cφ * A * B * H ^ (P₁ + P₂) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  unfold twoBlockSection
  rw [hsum, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc Real.sqrt (leviModulus ℝ r t (leviOf g)) * ‖_‖ ≤
      Real.sqrt (leviModulus ℝ r t (leviOf g)) * ((M₁ : ℝ) * M₂ * Cφ * A * B * H ^ (P₁ + P₂)) :=
        mul_le_mul_of_nonneg_left hΛ (Real.sqrt_nonneg _)
    _ = _ := by ring

end Langlands.Global.CuspidalPairEisenstein.LocalJacquet.RealTwoBlock
