import Langlands.Representation.NormalizedIntertwining.Archimedean.SingletonAdjacentIntegral
import Langlands.Representation.NormalizedIntertwining.Archimedean.PrincipalSeriesContinuation
import Langlands.Geometry.Manifold.SmoothGroupParametricIntegral

/-!
# Landing of the adjacent intertwining integral for blocks of size one

For blocks of size one and an adjacent transposition `σ = (i j)`, `j = i + 1`, the integral
`g ↦ ∫ f(c(z) g) dμ(z)` along the signed chart `c(z) = w_σ⁻¹ n(z)`, where `w_σ` is the signed
Tits representative `weylRepresentative` of `σ`, so that `c(z)` has block `[[0, -1], [1, z]]`
in rows `i, j`, defines a map of
`(𝔤, K)`-modules `I(π, s) → I(σπ, σs)` whenever it is locally uniformly dominated. See the
paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator NNReal TensorProduct Topology

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean BlockShape MeasureTheory

variable {F : Type} [RCLike F] {n : ℕ} {i j : Fin n}

/-! ### Matrix identities for the signed chart -/

theorem swapMatrix_mul_mul_swapMatrix_apply (i j : Fin n) (M : Matrix (Fin n) (Fin n) F)
    (a b : Fin n) :
    (Matrix.swap F i j * M * Matrix.swap F i j) a b = M (Equiv.swap i j a) (Equiv.swap i j b) := by
  rw [Matrix.swap, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv, Equiv.symm_swap]
  rfl

theorem adjacentSwap_le_or {a b : Fin n} (hij : (j : ℕ) = (i : ℕ) + 1) (hab : b ≤ a) :
    Equiv.swap i j b ≤ Equiv.swap i j a ∨ (Equiv.swap i j a = i ∧ Equiv.swap i j b = j) := by
  have hs : ∀ x : Fin n, ((Equiv.swap i j x : Fin n) : ℕ) =
      (if (x : ℕ) = i then j else if (x : ℕ) = j then i else x : ℕ) := by
    intro x
    rw [Equiv.swap_apply_def]
    split_ifs <;> simp_all [Fin.ext_iff]
  rw [Fin.le_iff_val_le_val] at hab
  rw [Fin.le_iff_val_le_val, Fin.ext_iff, Fin.ext_iff, hs a, hs b]
  split_ifs <;> omega

/-- Conjugation by an invertible diagonal matrix preserves the upper unitriangular group. -/
theorem diagonalUnits_conj_mem_upperUnipotent (d : Fin n → Fˣ)
    {v : Langlands.GeneralLinear n F} (hv : v ∈ upperUnipotent n F) :
    Iwasawa.diagonalUnits d * v * (Iwasawa.diagonalUnits d)⁻¹ ∈ upperUnipotent n F := by
  rw [← map_inv, mem_upperUnipotent_iff]
  have hv' := (mem_upperUnipotent_iff n F v).mp hv
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · change (Matrix.diagonal (fun k => (d k : F)) * (v : Matrix (Fin n) (Fin n) F) *
      Matrix.diagonal (fun k => ((d⁻¹) k : F))) a b = 0
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hv'.1 a b hab]
    simp
  · change (Matrix.diagonal (fun k => (d k : F)) * (v : Matrix (Fin n) (Fin n) F) *
      Matrix.diagonal (fun k => ((d⁻¹) k : F))) a a = 1
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hv'.2 a]
    simp

theorem permutation_swap_val (i j : Fin n) :
    ((permutation n F (Equiv.swap i j) : Langlands.GeneralLinear n F) :
      Matrix (Fin n) (Fin n) F) = Matrix.swap F i j := by
  rw [permutation_coe, Equiv.swap_inv]
  rfl

/-- Right multiplication of the signed chart by an upper unitriangular matrix `u` adds `u_{ij}`
to the chart coordinate, up to an upper unitriangular factor on the left. -/
theorem adjacentSignedChart_mul_unipotent (hij : (j : ℕ) = (i : ℕ) + 1)
    {u : Langlands.GeneralLinear n F} (hu : u ∈ upperUnipotent n F) (z : F) :
    ∃ v ∈ upperUnipotent n F,
      adjacentSignedChart F i j (by omega) z * u =
        v * adjacentSignedChart F i j (by omega) (z + (u : Matrix (Fin n) (Fin n) F) i j) := by
  have hne : i ≠ j := by omega
  have hlt : i < j := by rw [Fin.lt_def]; omega
  set c := (u : Matrix (Fin n) (Fin n) F) i j with hc
  let t : F → Langlands.GeneralLinear n F := fun w =>
    Matrix.GeneralLinearGroup.transvection i j hne w
  let s : Langlands.GeneralLinear n F := permutation n F (Equiv.swap i j)
  let D : Langlands.GeneralLinear n F := Iwasawa.diagonalUnits (adjacentDiagonal F i j (-1) 1)
  have ht : ∀ w, t w ∈ upperUnipotent n F := fun w => by
    have h := transvection_mem_singletons_unipotentSubgroup (F := F) hlt w
    rwa [singletons_unipotentSubgroup] at h
  let m := t z * u * t (-(z + c))
  have hm : m ∈ upperUnipotent n F := mul_mem (mul_mem (ht z) hu) (ht _)
  have hu' := (mem_upperUnipotent_iff n F u).mp hu
  have hmij : (m : Matrix (Fin n) (Fin n) F) i j = 0 := by
    change (Matrix.transvection i j z * (u : Matrix (Fin n) (Fin n) F) *
      Matrix.transvection i j (-(z + c))) i j = 0
    rw [Matrix.mul_transvection_apply_same, Matrix.transvection_mul_apply_same,
      Matrix.transvection_mul_apply_same, hu'.2 j, hu'.2 i, hu'.1 j i hlt, ← hc]
    ring
  have hm' := (mem_upperUnipotent_iff n F m).mp hm
  have hconj : s * m * s ∈ upperUnipotent n F := by
    rw [mem_upperUnipotent_iff]
    refine ⟨fun a b hab => ?_, fun a => ?_⟩
    · change ((s : Matrix (Fin n) (Fin n) F) * m * s) a b = 0
      rw [permutation_swap_val, swapMatrix_mul_mul_swapMatrix_apply]
      rcases adjacentSwap_le_or hij hab.le with h | ⟨ha, hb⟩
      · exact hm'.1 _ _ (lt_of_le_of_ne h fun he => hab.ne ((Equiv.swap i j).injective he))
      · rw [ha, hb]
        exact hmij
    · change ((s : Matrix (Fin n) (Fin n) F) * m * s) a a = 1
      rw [permutation_swap_val, swapMatrix_mul_mul_swapMatrix_apply]
      exact hm'.2 _
  have hsq : s * s = 1 := by
    rw [← map_mul, Equiv.swap_mul_self, map_one]
  have htt : t (-(z + c)) * t (z + c) = 1 := by
    apply Units.ext
    change Matrix.transvection i j (-(z + c)) * Matrix.transvection i j (z + c) = 1
    rw [Matrix.transvection_mul_transvection_same i j hne]
    simp
  refine ⟨D * (s * m * s) * D⁻¹, diagonalUnits_conj_mem_upperUnipotent _ hconj, ?_⟩
  change D * (s * t z) * u = D * (s * m * s) * D⁻¹ * (D * (s * t (z + c)))
  simp only [m, mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc s s, hsq, one_mul, htt, mul_one]

theorem transvection_mul_diagonalUnits (hne : i ≠ j) (a : Fin n → Fˣ) (z : F) :
    Matrix.GeneralLinearGroup.transvection i j hne z * Iwasawa.diagonalUnits a =
      Iwasawa.diagonalUnits a *
        Matrix.GeneralLinearGroup.transvection i j hne (((a j : F) / (a i : F)) * z) := by
  apply Units.ext
  change Matrix.transvection i j z * Matrix.diagonal (fun k => (a k : F)) =
    Matrix.diagonal (fun k => (a k : F)) *
      Matrix.transvection i j (((a j : F) / (a i : F)) * z)
  ext p q
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transvection, Matrix.add_apply]
  by_cases hpq : p = q
  · subst q
    have h : ¬(i = p ∧ j = p) := fun h => hne (h.1.trans h.2.symm)
    simp [h]
  · by_cases h : i = p ∧ j = q
    · obtain ⟨rfl, rfl⟩ := h
      simp only [Matrix.one_apply_ne hpq, Matrix.single_apply_same, zero_add]
      field_simp [(a i).ne_zero]
    · simp [Matrix.one_apply_ne hpq, h]

/-- Right multiplication of the signed chart by a diagonal matrix. -/
theorem adjacentSignedChart_mul_diagonalUnits (hne : i ≠ j) (a : Fin n → Fˣ) (z : F) :
    adjacentSignedChart F i j hne z * Iwasawa.diagonalUnits a =
      Iwasawa.diagonalUnits (fun k => a (Equiv.swap i j k)) *
        adjacentSignedChart F i j hne (((a j : F) / (a i : F)) * z) := by
  have hs : permutation n F (Equiv.swap i j) * Iwasawa.diagonalUnits a =
      Iwasawa.diagonalUnits (fun k => a (Equiv.swap i j k)) *
        permutation n F (Equiv.swap i j) := by
    simpa only [Equiv.swap_inv] using permutation_mul_diagonalUnits n (Equiv.swap i j) a
  have hD : ∀ b c : Fin n → Fˣ, Iwasawa.diagonalUnits b * Iwasawa.diagonalUnits c =
      Iwasawa.diagonalUnits c * Iwasawa.diagonalUnits b := fun b c => by
    rw [← map_mul, ← map_mul, mul_comm]
  simp only [adjacentSignedChart, mul_assoc]
  rw [transvection_mul_diagonalUnits hne, ← mul_assoc (permutation n F (Equiv.swap i j)), hs,
    ← mul_assoc, ← mul_assoc, hD, mul_assoc, mul_assoc]

theorem adjacentSignedChart_mul_transvection (hne : i ≠ j) (z c : F) :
    adjacentSignedChart F i j hne z * Matrix.GeneralLinearGroup.transvection i j hne c =
      adjacentSignedChart F i j hne (z + c) := by
  simp only [adjacentSignedChart, mul_assoc]
  congr 2
  apply Units.ext
  change Matrix.transvection i j z * Matrix.transvection i j c = Matrix.transvection i j (z + c)
  rw [Matrix.transvection_mul_transvection_same i j hne]

/-! ### Characters of the singleton Levi -/

theorem blockHalfExponent_singletons_adjacent (hij : (j : ℕ) = (i : ℕ) + 1) :
    blockHalfExponent (singletons n).size i - blockHalfExponent (singletons n).size j = 1 := by
  have hstart (a : Fin n) : RealLeviChart.start (singletons n).size a = (a : ℕ) := by
    rw [RealLeviChart.start]
    calc
      _ = ∑ b ∈ Finset.range (a : ℕ), (1 : ℕ) := by
        apply Finset.sum_congr rfl
        intro b hb
        rw [dite_eq_left ((Finset.mem_range.mp hb).trans a.isLt), singletons_size]
      _ = _ := by simp
  rw [blockHalfExponent_eq_rank, blockHalfExponent_eq_rank, hstart i, hstart j,
    hij, singletons_size]
  push_cast
  ring

theorem exists_singletonLevi_eq (m : (singletons n).Levi F) :
    ∃ t : Fin n → Fˣ, singletonLevi F t = m := by
  refine ⟨fun k => Matrix.GeneralLinearGroup.det (m k), ?_⟩
  funext k
  apply Units.ext
  ext a b
  rw [singletonLevi_apply]
  fin_cases a
  fin_cases b
  simp [GeneralLinear.scalar, Matrix.det_unique]

theorem leviEmbedding_singletonLevi (t : Fin n → Fˣ) :
    (singletons n).leviEmbedding F (singletonLevi F t) = Iwasawa.diagonalUnits t := by
  apply Units.ext
  rw [Iwasawa.diagonalUnits_val, leviEmbedding_singletonLevi_val]

/-- The weight `|t|^{s_k + ρ_k} χ_k(t)` of the `k`-th coordinate. -/
def singletonCoordinateWeight (χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ)
    (s : Fin n → ℂ) (ρ : Fin n → ℂ) (k : Fin n) (t : Fˣ) : ℂ :=
  (((normalizedAbsUnits F t : ℝ≥0) : ℝ) : ℂ) ^ (s k + ρ k) * (χ k (GeneralLinear.scalar t) : ℂ)

theorem characterInducingMultiplier_singletonLevi
    (χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ) (s : Fin n → ℂ) (t : Fin n → Fˣ) :
    characterInducingMultiplier (B := singletons n) χ s (singletonLevi F t) =
      ∏ k, singletonCoordinateWeight χ s
        (fun k => (blockHalfExponent (singletons n).size k : ℂ)) k (t k) := by
  have hpoint (u : Fˣ) :
      normalizedDeterminantAbs F 1 (GeneralLinear.scalar u) = normalizedAbsUnits F u := by
    change normalizedAbsUnits F (Matrix.GeneralLinearGroup.det
      (GeneralLinear.scalar u : Langlands.GeneralLinear 1 F)) = _
    congr 1
    simp [GeneralLinear.scalar, Matrix.GeneralLinearGroup.det_scalar]
  unfold characterInducingMultiplier inducingCharacter
  rw [← Finset.prod_mul_distrib]
  simp only [singletons_size, singletonLevi_apply, hpoint]
  rfl

/-- The character identity behind the covariance of the adjacent intertwining integral: the
character of `(σπ, σs)` at `t` is the character of `(π, s)` at the swapped diagonal times the
inverse of the Jacobian `|t_j / t_i|`. -/
theorem characterInducingMultiplier_adjacent_swap (hij : (j : ℕ) = (i : ℕ) + 1)
    (χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ) (s : Fin n → ℂ) (t : Fin n → Fˣ) :
    characterInducingMultiplier (B := singletons n) χ s
        (singletonLevi F fun k => t (Equiv.swap i j k)) *
        (((normalizedAbsUnits F (t j / t i) : ℝ≥0) : ℝ) : ℂ)⁻¹ =
      characterInducingMultiplier (B := singletons n) (fun k => χ ((Equiv.swap i j)⁻¹ k))
        (fun k => s ((Equiv.swap i j)⁻¹ k)) (singletonLevi F t) := by
  classical
  have hne : i ≠ j := by omega
  set ρ : Fin n → ℂ := fun k => (blockHalfExponent (singletons n).size k : ℂ) with hρ
  have hρij : ρ i - ρ j = 1 := by
    simp only [hρ]
    exact_mod_cast blockHalfExponent_singletons_adjacent hij
  set N : Fˣ → ℂ := fun u => (((normalizedAbsUnits F u : ℝ≥0) : ℝ) : ℂ) with hN
  have hNpos : ∀ u, 0 < (((normalizedAbsUnits F u : ℝ≥0) : ℝ)) := fun u => by
    exact_mod_cast (normalizedAbsUnits F u).ne_zero.bot_lt
  have hN0 : ∀ u, N u ≠ 0 := fun u => Complex.ofReal_ne_zero.mpr (hNpos u).ne'
  rw [characterInducingMultiplier_singletonLevi, characterInducingMultiplier_singletonLevi]
  simp only [Equiv.swap_inv]
  -- Reindex the left product by the transposition.
  have hre : (∏ k, singletonCoordinateWeight χ s ρ k (t (Equiv.swap i j k))) =
      ∏ k, singletonCoordinateWeight χ s ρ (Equiv.swap i j k) (t k) :=
    Fintype.prod_equiv (Equiv.swap i j) _ _ fun k => by rw [Equiv.swap_apply_self]
  rw [hre]
  have hterm : ∀ k, singletonCoordinateWeight χ s ρ (Equiv.swap i j k) (t k) =
      singletonCoordinateWeight (fun k => χ (Equiv.swap i j k)) (fun k => s (Equiv.swap i j k))
        ρ k (t k) * N (t k) ^ (ρ (Equiv.swap i j k) - ρ k) := by
    intro k
    simp only [singletonCoordinateWeight]
    rw [mul_right_comm, ← Complex.cpow_add _ _ (hN0 (t k))]
    congr 2
    ring
  simp only [hterm, Finset.prod_mul_distrib]
  have hcorr : (∏ k, N (t k) ^ (ρ (Equiv.swap i j k) - ρ k)) = N (t j / t i) := by
    rw [← Finset.prod_subset (Finset.subset_univ {i, j}) fun k _ hk => by
      have hki : k ≠ i := fun h => hk (by simp [h])
      have hkj : k ≠ j := fun h => hk (by simp [h])
      rw [Equiv.swap_apply_of_ne_of_ne hki hkj, sub_self, Complex.cpow_zero]]
    rw [Finset.prod_pair hne, Equiv.swap_apply_left, Equiv.swap_apply_right]
    have h1 : ρ j - ρ i = -1 := by linear_combination -hρij
    have h2 : ρ i - ρ j = 1 := hρij
    rw [h1, h2, Complex.cpow_neg_one, Complex.cpow_one]
    simp only [hN, map_div, Units.val_div_eq_div_val, NNReal.coe_div]
    push_cast
    field_simp [hN0]
  rw [hcorr, mul_assoc, mul_inv_cancel₀ (hN0 _), mul_one]

/-! ### Covariance of the chart integral -/

section ChartIntegral

variable [MeasurableSpace F]

/-- The integral `g ↦ ∫ f(c(z) g) dμ(z)` along the signed adjacent chart. -/
def adjacentChartIntegral (hne : i ≠ j) (μ : Measure F) (f : Langlands.GeneralLinear n F → ℂ)
    (g : Langlands.GeneralLinear n F) : ℂ :=
  ∫ z, f (adjacentSignedChart F i j hne z * g) ∂μ

theorem adjacentChartIntegral_unipotent [BorelSpace F] (hij : (j : ℕ) = (i : ℕ) + 1)
    (μ : Measure F) [μ.IsAddLeftInvariant] {f : Langlands.GeneralLinear n F → ℂ}
    (hf : ∀ u ∈ upperUnipotent n F, ∀ g, f (u * g) = f g)
    {u : Langlands.GeneralLinear n F} (hu : u ∈ upperUnipotent n F)
    (g : Langlands.GeneralLinear n F) :
    adjacentChartIntegral (i := i) (j := j) (by omega) μ f (u * g) =
      adjacentChartIntegral (i := i) (j := j) (by omega) μ f g := by
  unfold adjacentChartIntegral
  have h : ∀ z, f (adjacentSignedChart F i j (by omega) z * (u * g)) =
      f (adjacentSignedChart F i j (by omega) ((u : Matrix (Fin n) (Fin n) F) i j + z) * g) := by
    intro z
    obtain ⟨v, hv, he⟩ := adjacentSignedChart_mul_unipotent hij hu z
    rw [← mul_assoc, he, mul_assoc, hf v hv, add_comm]
  simp_rw [h]
  exact integral_add_left_eq_self
    (fun z => f (adjacentSignedChart F i j (by omega) z * g)) _

theorem adjacentChartIntegral_diagonalUnits (hne : i ≠ j) (μ : Measure F)
    (hscale : ∀ (φ : F → ℂ) (c : Fˣ), ∫ z, φ ((c : F) * z) ∂μ =
      (((normalizedAbsUnits F c : ℝ≥0) : ℝ) : ℂ)⁻¹ * ∫ z, φ z ∂μ)
    {f : Langlands.GeneralLinear n F → ℂ} {w : (Fin n → Fˣ) → ℂ}
    (hf : ∀ a g, f (Iwasawa.diagonalUnits a * g) = w a * f g) (a : Fin n → Fˣ)
    (g : Langlands.GeneralLinear n F) :
    adjacentChartIntegral hne μ f (Iwasawa.diagonalUnits a * g) =
      w (fun k => a (Equiv.swap i j k)) *
        (((normalizedAbsUnits F (a j / a i) : ℝ≥0) : ℝ) : ℂ)⁻¹ *
          adjacentChartIntegral hne μ f g := by
  unfold adjacentChartIntegral
  have h : ∀ z, f (adjacentSignedChart F i j hne z * (Iwasawa.diagonalUnits a * g)) =
      w (fun k => a (Equiv.swap i j k)) *
        f (adjacentSignedChart F i j hne (((a j / a i : Fˣ) : F) * z) * g) := by
    intro z
    rw [← mul_assoc, adjacentSignedChart_mul_diagonalUnits, mul_assoc, hf,
      Units.val_div_eq_div_val]
  simp_rw [h]
  rw [integral_const_mul, hscale (fun z => f (adjacentSignedChart F i j hne z * g)), mul_assoc]

end ChartIntegral

/-! ### Landing in the permuted induction -/

theorem continuous_transvectionUnits (hne : i ≠ j) :
    Continuous fun z : F => Matrix.GeneralLinearGroup.transvection i j hne z := by
  apply Units.continuous_iff.mpr
  constructor <;> apply continuous_pi <;> intro a <;> apply continuous_pi <;> intro b
  · change Continuous (fun z : F => Matrix.transvection i j z a b)
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> fun_prop
  · change Continuous (fun z : F => Matrix.transvection i j (-z) a b)
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
    split_ifs <;> fun_prop

theorem continuous_adjacentSignedChart (hne : i ≠ j) :
    Continuous (adjacentSignedChart F i j hne) := by
  unfold adjacentSignedChart
  exact continuous_const.mul (continuous_const.mul (continuous_transvectionUnits hne))

/-- The adjacent transposition `(i j)`, as a permutation of the blocks of the singleton shape
(whose number of blocks is `n` by definition). -/
abbrev adjacentPerm (i j : Fin n) : Equiv.Perm (Fin (singletons n).length) :=
  Equiv.swap i j

section Landing

variable [MeasurableSpace F]

/-- The standard integral of an adjacent swap of singleton blocks is the integral along the
signed chart. -/
private theorem adjacentSwapIntegrand_eq_chart (hij : (j : ℕ) = (i : ℕ) + 1) (μ : Measure F)
    (f : Langlands.GeneralLinear n F → ℂ) (g : Langlands.GeneralLinear n F)
    (h : Integrable (fun z => f (adjacentSignedChart F i j (by omega) z * g)) μ) :
    Integrable (adjacentSwapIntegrand F i j f g) (Measure.pi fun _ => μ) ∧
      ∫ x, adjacentSwapIntegrand F i j f g x ∂(Measure.pi fun _ => μ) =
        ∫ z, f (adjacentSignedChart F i j (by omega) z * g) ∂μ := by
  let := adjacentSwapCoordinatesUnique hij
  let e := MeasurableEquiv.funUnique (InversionCoordinates (singletons n) (Equiv.swap i j)) F
  have he : MeasurePreserving e (Measure.pi fun _ => μ) μ :=
    measurePreserving_adjacentSwapCoordinate F hij μ
  have hfun : adjacentSwapIntegrand F i j f g =
      (fun z => f (adjacentSignedChart F i j (by omega) z * g)) ∘ e := by
    funext x
    simp only [adjacentSwapIntegrand, Function.comp_apply,
      inv_weyl_mul_inversionRadical_adjacent F hij]
    rfl
  rw [hfun]
  exact ⟨(he.integrable_comp_emb e.measurableEmbedding).mpr h,
    he.integral_comp' (fun z => f (adjacentSignedChart F i j (by omega) z * g))⟩

variable [BorelSpace F]

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Landing of the adjacent intertwining integral.** Equip `F` with its Borel σ-algebra. Let `π`
consist of characters `χ_k` of `GL_1(F)`, let `(i j)` be an adjacent transposition and let `μ` be
an additive Haar measure on `F` scaling by `|c|⁻¹` under `z ↦ c z`. If for every `f ∈ I(π, s)_K` the integrand `z ↦ f(c(z) g)` is
dominated by an integrable function locally uniformly in `g`, then the standard intertwining
integral is a map of `(𝔤, K)`-modules `I(π, s) → I((i j)π, (i j)s)`. -/
theorem exists_adjacentIntertwining (hij : (j : ℕ) = (i : ℕ) + 1)
    {π : Blocks F (singletons n)} {s : Fin n → ℂ}
    (χ : Fin n → Langlands.GeneralLinear 1 F →* ℂˣ)
    (hχ : ∀ a (v : (π a).KFinite) g, v.val g = (χ a g : ℂ) * v.val 1)
    (hχmem : ∀ a, (fun x => (χ a x : ℂ)) ∈ (π a).space)
    (μ : Langlands.HarmonicAnalysis.AdditiveHaarMeasure F)
    (hscale : ∀ (φ : F → ℂ) (c : Fˣ), ∫ z, φ ((c : F) * z) ∂μ.measure =
      (((normalizedAbsUnits F c : ℝ≥0) : ℝ) : ℂ)⁻¹ * ∫ z, φ z ∂μ.measure)
    (hdom : ∀ (f : inducedKFinite π s) (g₀ : Langlands.GeneralLinear n F), ∃ U ∈ 𝓝 g₀,
      ∃ bound : F → ℝ, Integrable bound μ.measure ∧
        ∀ z, ∀ g ∈ U, ‖f.val (adjacentSignedChart F i j (by omega) z * g)‖ ≤ bound z) :
    ∃ A : InducedMap π s (permutedBlocks (adjacentPerm i j) π)
        (permutedParameter (adjacentPerm i j) s),
      IsIntertwiningIntegral μ (adjacentPerm i j) π s A := by
  classical
  have hne : i ≠ j := by omega
  let c : F → Langlands.GeneralLinear n F := adjacentSignedChart F i j hne
  have hcont : Continuous c := continuous_adjacentSignedChart hne
  have hmeas : ∀ (f : inducedKFinite π s) g,
      AEStronglyMeasurable (fun z => f.val (c z * g)) μ.measure := fun f g =>
    (f.2.1.1.continuous.comp (hcont.mul continuous_const)).aestronglyMeasurable
  have hint : ∀ (f : inducedKFinite π s) g, Integrable (fun z => f.val (c z * g)) μ.measure := by
    intro f g
    obtain ⟨U, hU, bound, hb, hle⟩ := hdom f g
    exact Integrable.mono' hb (hmeas f g)
      (Filter.Eventually.of_forall fun z => hle z g (mem_of_mem_nhds hU))
  -- The integral, as a linear map to functions on `GL_n(F)`.
  let L₀ : inducedKFinite π s →ₗ[ℂ] (Langlands.GeneralLinear n F → ℂ) :=
    { toFun := fun f g => ∫ z, f.val (c z * g) ∂μ.measure
      map_add' := fun f₁ f₂ => funext fun g => integral_add (hint f₁ g) (hint f₂ g)
      map_smul' := fun a f => funext fun g => integral_smul a fun z => f.val (c z * g) }
  -- Smoothness, and differentiation under the integral sign.
  obtain ⟨hsm, hder⟩ :=
    Langlands.Geometry.Manifold.contMDiff_integral_of_dominated_invariantDerivatives
      (E := Matrix (Fin n) (Fin n) F) (G := Langlands.GeneralLinear n F) (μ := μ.measure)
      (f := fun (a : inducedKFinite π s) z g => a.val (c z * g))
      (fun (X : Matrix (Fin n) (Fin n) F) a => inducedLie π s (1 ⊗ₜ X) a)
      (fun a z => a.2.1.1.comp contMDiff_mul_left)
      (fun a z X => by
        funext g
        rw [Langlands.Geometry.Manifold.groupDirectionalValue_leftTranslation, inducedLie,
          kFiniteLie_one_tmul_apply_coe]
        rfl)
      (fun a g => hmeas a g) hdom
  -- Right translations by `K`.
  have hK0 : ∀ (k : Matrix.unitaryGroup (Fin n) F) f g,
      L₀ (inducedRep π s k f) g = L₀ f (g * Unitary.toUnits k) := by
    intro k f g
    change ∫ z, f.val (c z * g * Unitary.toUnits k) ∂μ.measure =
      ∫ z, f.val (c z * (g * Unitary.toUnits k)) ∂μ.measure
    simp_rw [mul_assoc]
  have hfin : ∀ v : inducedKFinite π s, ∃ E : Submodule ℂ (inducedKFinite π s),
      FiniteDimensional ℂ E ∧ ∀ k, inducedRep π s (compactToUnitary k) v ∈ E := by
    intro v
    let S := Submodule.span ℂ (Set.range fun k : unitaryCompact F n =>
      Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F) (k : Langlands.GeneralLinear n F)
        (v : Langlands.GeneralLinear n F → ℂ))
    have hv : (v : Langlands.GeneralLinear n F → ℂ) ∈ inducedSpace π s ⊓
        kFiniteVectors (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F))
          (unitaryCompact F n) := v.2
    have hS : FiniteDimensional ℂ S := (Submodule.mem_inf.mp hv).2
    refine ⟨S.comap (inducedKFinite π s).subtype, ?_, fun k => ?_⟩
    · refine FiniteDimensional.of_injective
        ((inducedKFinite π s).subtype.restrict (p := S.comap (inducedKFinite π s).subtype)
          (q := S) fun x hx => hx) ?_
      intro x y hxy
      have h2 := congrArg Subtype.val hxy
      exact Subtype.ext (Subtype.ext h2)
    · change Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F)
        (Unitary.toUnits (compactToUnitary k)) (v : Langlands.GeneralLinear n F → ℂ) ∈ S
      rw [toUnits_compactToUnitary]
      exact Submodule.subset_span ⟨k, rfl⟩
  have hkfin : ∀ f, L₀ f ∈ kFiniteVectors
      (Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F)) (unitaryCompact F n) := by
    intro f
    obtain ⟨E, hE, hEk⟩ := hfin f
    have hle : Submodule.span ℂ (Set.range fun k : unitaryCompact F n =>
        Whittaker.rightTranslation ℂ (Langlands.GeneralLinear n F)
          (k : Langlands.GeneralLinear n F) (L₀ f)) ≤ E.map L₀ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine Submodule.mem_map.mpr ⟨inducedRep π s (compactToUnitary k) f, hEk k, ?_⟩
      funext g
      rw [hK0, toUnits_compactToUnitary]
      rfl
    exact Submodule.finiteDimensional_of_le hle
  -- Covariance: the integral lies in `I((i j)π, (i j)s)`.
  have hU0 : ∀ f : inducedKFinite π s, ∀ u ∈ upperUnipotent n F, ∀ g,
      f.val (u * g) = f.val g := by
    intro f u hu g
    have hcov : f.val ∈ covariantFunctions π s := f.2.1.2 []
    have hu' : u ∈ (singletons n).unipotentSubgroup F := by
      rw [singletons_unipotentSubgroup]
      exact hu
    exact hcov.1 u hu' g
  let χ' : ∀ k : Fin (permutedShape (singletons n) (adjacentPerm i j)).length,
      Langlands.GeneralLinear ((permutedShape (singletons n) (adjacentPerm i j)).size k) F →* ℂˣ :=
    fun k => χ ((Equiv.swap i j)⁻¹ k)
  have hχ'mem : ∀ k, (fun x => (χ' k x : ℂ)) ∈ ((permutedBlocks (adjacentPerm i j) π) k).space :=
    fun k => hχmem _
  have hmem : ∀ f : inducedKFinite π s, L₀ f ∈
      inducedKFinite (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) s) := by
    intro f
    refine mem_inducedKFinite_of_character_covariance χ' hχ'mem (hsm f)
      ⟨fun u hu g => ?_, fun m g => ?_⟩ (hkfin f)
    · have hu' : u ∈ (singletons n).unipotentSubgroup F := hu
      rw [singletons_unipotentSubgroup] at hu'
      exact adjacentChartIntegral_unipotent hij μ.measure (hU0 f) hu' g
    · obtain ⟨t, rfl⟩ := exists_singletonLevi_eq (F := F) (n := n) m
      have hlev : (permutedShape (singletons n) (adjacentPerm i j)).leviEmbedding F
          (singletonLevi F t) = Iwasawa.diagonalUnits t := leviEmbedding_singletonLevi t
      have hmult : characterInducingMultiplier (B := permutedShape (singletons n) (adjacentPerm i j))
          χ' (permutedParameter (adjacentPerm i j) s) (singletonLevi F t) =
          characterInducingMultiplier (B := singletons n) (fun k => χ ((Equiv.swap i j)⁻¹ k))
            (fun k => s ((Equiv.swap i j)⁻¹ k)) (singletonLevi F t) := rfl
      rw [hlev, hmult, ← characterInducingMultiplier_adjacent_swap hij χ s t]
      exact adjacentChartIntegral_diagonalUnits hne μ.measure hscale
        (w := fun a => characterInducingMultiplier (B := singletons n) χ s (singletonLevi F a))
        (fun a g => inducedKFinite_apply_diagonalUnits χ hχ f a g) t g
  -- The `(𝔤, K)`-map.
  let T : inducedKFinite π s →ₗ[ℂ]
      inducedKFinite (permutedBlocks (adjacentPerm i j) π) (permutedParameter (adjacentPerm i j) s) :=
    LinearMap.codRestrict _ L₀ hmem
  have hK : ∀ k f, T (inducedRep π s k f) = inducedRep _ _ k (T f) := by
    intro k f
    apply Subtype.ext
    funext g
    exact hK0 k f g
  have hL : ∀ (X : Matrix (Fin n) (Fin n) F) f,
      T (inducedLie π s (1 ⊗ₜ X) f) = inducedLie _ _ (1 ⊗ₜ X) (T f) := by
    intro X f
    have hR : ((inducedLie (permutedBlocks (adjacentPerm i j) π)
        (permutedParameter (adjacentPerm i j) s) (1 ⊗ₜ X) (T f) :
          inducedKFinite (permutedBlocks (adjacentPerm i j) π)
            (permutedParameter (adjacentPerm i j) s)) : Langlands.GeneralLinear n F → ℂ) =
        rightDerivative (matrixModel F n) X (L₀ f) := by
      rw [inducedLie, kFiniteLie_one_tmul_apply_coe]
      rfl
    apply Subtype.ext
    rw [hR]
    exact (hder f X).symm
  refine ⟨⟨T, mem_coefficientIntertwiners_of_real T hK hL⟩, ?_⟩
  intro f g
  exact adjacentSwapIntegrand_eq_chart hij μ.measure f.val g (hint f g)

end Landing

end Langlands.NormalizedIntertwining.Archimedean
