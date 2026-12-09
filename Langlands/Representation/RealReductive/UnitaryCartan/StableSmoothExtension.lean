import Langlands.Representation.RealReductive.UnitaryCartan.StableSchurCoefficients
import Langlands.Representation.RealReductive.UnitaryVandermondeJets

/-!
# Smooth extension of the stable orbital integral on the diagonal torus

For `G = productUnitaryGroup ι n p`, a Haar measure `μG`, `c > 0` and a test function `f`
whose stable orbital integrals vanish at the regular non-elliptic points, this file shows that
the stable orbital integral on the diagonal torus is the restriction to the regular angles of the
smooth function
`θ ↦ ∑_λ (|W| / (c N₀)) (∫_G f · conj(χ_λ) dμG) s_λ(θ)`,
the sum running over the families `λ` of non-increasing integral weights, where
`N₀ = (n!)^{|ι|} (2π)^{|ι| n}`. This proves `UnitaryStableSmoothExtensionStatement` from the
existence of stable class measures at regular points, the Casimir shift of characters, and the
completeness, orthogonality and polynomial growth of the torus Schur functions.
-/

open Filter Function MeasureTheory MeasureTheory.Measure Set
open scoped Topology ContDiff ENNReal

noncomputable section

namespace Langlands.RealReductive

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {p : ι → ℕ}

local notation "E" => TorusAngles ι n
local notation "W" => UnitaryWeylGroup ι n
local notation "V" => vandermonde ι n
local notation "G" => productUnitaryGroup ι n p

/-! ### The circle coordinates -/

theorem circlePoint_zpow (x : ℝ) (m : ℤ) : circlePoint x ^ m = circlePoint (m * x) := by
  rw [circlePoint, circlePoint, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

theorem prod_circlePoint {κ : Type*} (s : Finset κ) (x : κ → ℝ) :
    ∏ k ∈ s, circlePoint (x k) = circlePoint (∑ k ∈ s, x k) := by
  simp only [circlePoint, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]

theorem circlePoint_sub_int_mul_two_pi (x : ℝ) (k : ℤ) :
    circlePoint (x - k * (2 * Real.pi)) = circlePoint x := by
  rw [sub_eq_add_neg, circlePoint_add]
  have h : circlePoint (-(k * (2 * Real.pi))) = 1 := by
    rw [circlePoint, ← Complex.exp_int_mul_two_pi_mul_I (-k)]
    congr 1
    push_cast
    ring
  rw [h, mul_one]

/-! ### Smoothness and Weyl symmetry of the torus Schur functions -/

/-- Evaluating a complex multivariate polynomial at smooth functions gives a smooth function. -/
theorem contDiff_eval_mvPolynomial {σ F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → σ → ℂ} (hg : ∀ s, ContDiff ℝ ∞ fun x => g x s) (P : MvPolynomial σ ℂ) :
    ContDiff ℝ ∞ fun x => MvPolynomial.eval (g x) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add P Q hP hQ => simpa using hP.add hQ
  | mul_X P s hP => simpa using hP.mul (hg s)

omit [DecidableEq ι] in
/-- The torus Schur functions are smooth. -/
theorem contDiff_torusSchurValue (lam : ι → Fin n → ℤ) :
    ContDiff ℝ ∞ (torusSchurValue ι n lam) := by
  have hcp : ∀ r : ι × Fin n, ContDiff ℝ ∞ fun θ : E => circlePoint (θ r) :=
    fun r => contDiff_circlePoint.comp (contDiff_apply ℝ (fun _ : ι × Fin n => ℝ) r)
  unfold torusSchurValue
  refine contDiff_prod fun i _ => ContDiff.mul ?_ ?_
  · have h : (fun θ : E => (∏ a : Fin n, circlePoint (θ (i, a))) ^ torusLastWeight (lam i)) =
        fun θ => circlePoint ((torusLastWeight (lam i) : ℝ) * ∑ a : Fin n, θ (i, a)) := by
      funext θ
      rw [prod_circlePoint, circlePoint_zpow]
    rw [h]
    exact contDiff_circlePoint.comp
      (contDiff_const.mul (ContDiff.sum fun a _ => contDiff_apply ℝ (fun _ : ι × Fin n => ℝ) (i, a)))
  · exact contDiff_eval_mvPolynomial (fun a => hcp (i, a)) _

omit [DecidableEq ι] in
/-- The torus Schur functions are invariant under the Weyl permutations of the angles. -/
theorem torusSchurValue_permute (lam : ι → Fin n → ℤ) (w : W) (θ : E) :
    torusSchurValue ι n lam (permuteUnitaryAngles w θ) = torusSchurValue ι n lam θ := by
  have hs := isStablyConjugate_permuteUnitaryAngles (p := fun _ => 0) w θ
  have hc : charpolyCoeffs ι n (fun _ => 0)
        (torusPoint ι n (fun _ => 0) (permuteUnitaryAngles w θ)) =
      charpolyCoeffs ι n (fun _ => 0) (torusPoint ι n (fun _ => 0) θ) := by
    funext i k
    show (unitaryMatrices ι n _ (torusPoint ι n _ (permuteUnitaryAngles w θ)) i).charpoly.coeff k =
      (unitaryMatrices ι n _ (torusPoint ι n _ θ) i).charpoly.coeff k
    rw [IsStablyConjugate.charpoly_eq _ hs i]
  rw [← unitaryCharacter_torusPoint (p := fun _ => 0) lam (permuteUnitaryAngles w θ),
    ← unitaryCharacter_torusPoint (p := fun _ => 0) lam θ, unitaryCharacter_eq_coeffCharacter,
    unitaryCharacter_eq_coeffCharacter, hc]

omit [DecidableEq ι] in
theorem torusSchurValue_congr (lam : ι → Fin n → ℤ) {θ ψ : E}
    (h : ∀ r, circlePoint (θ r) = circlePoint (ψ r)) :
    torusSchurValue ι n lam θ = torusSchurValue ι n lam ψ := by
  simp only [torusSchurValue, h]

omit [DecidableEq ι] in
theorem norm_vandermonde_permute (w : W) (θ : E) :
    ‖V (permuteUnitaryAngles w θ)‖ = ‖V θ‖ := by
  rw [vandermonde_permuteUnitaryAngles, norm_mul, norm_unitaryWeylSign, one_mul]

omit [DecidableEq ι] in
theorem vandermonde_congr {θ ψ : E} (h : ∀ r, circlePoint (θ r) = circlePoint (ψ r)) :
    V θ = V ψ := by
  simp only [vandermonde, h]

/-! ### Summability over integral weights -/

/-- `∑_{z ∈ ℤ} (1 + |z|)⁻²` converges. -/
theorem summable_inv_one_add_abs_sq : Summable fun z : ℤ => ((1 + |(z : ℝ)|) ^ 2)⁻¹ := by
  have h1 : Summable fun z : ℤ => 1 / (z : ℝ) ^ 2 := Real.summable_one_div_int_pow.2 one_lt_two
  have h2 : Summable fun z : ℤ => if z = 0 then (1 : ℝ) else 0 :=
    summable_of_ne_finset_zero (s := {0}) fun z hz => by
      simp only [Finset.mem_singleton] at hz
      simp [hz]
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_) (h1.add h2)
  by_cases hz : z = 0
  · simp [hz]
  · have hz' : (z : ℝ) ≠ 0 := Int.cast_ne_zero.2 hz
    simp only [hz, ↓reduceIte, add_zero, one_div]
    refine inv_anti₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hz'))) ?_
    nlinarith [abs_nonneg (z : ℝ), sq_abs (z : ℝ)]

/-- If `u ≥ 0` is summable, then so is `x ↦ ∏_r u(x_r)` on functions from a finite type. -/
theorem summable_prod_apply {κ α : Type*} [Fintype κ] [DecidableEq κ] {u : α → ℝ}
    (hu0 : ∀ a, 0 ≤ u a) (hu : Summable u) : Summable fun x : κ → α => ∏ r, u (x r) := by
  classical
  refine summable_of_sum_le (c := ∏ _r : κ, ∑' a, u a)
    (fun x => Finset.prod_nonneg fun r _ => hu0 _) fun s => ?_
  calc ∑ x ∈ s, ∏ r, u (x r)
      ≤ ∑ x ∈ Fintype.piFinset fun r => s.image fun x => x r, ∏ r, u (x r) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_
          fun x _ _ => Finset.prod_nonneg fun r _ => hu0 _
        intro x hx
        rw [Fintype.mem_piFinset]
        exact fun r => Finset.mem_image_of_mem _ hx
    _ = ∏ r, ∑ a ∈ s.image fun x => x r, u a := (Finset.prod_univ_sum _ _).symm
    _ ≤ ∏ _r : κ, ∑' a, u a :=
        Finset.prod_le_prod₀ (fun r _ => Finset.sum_nonneg fun a _ => hu0 a)
          fun r _ => hu.sum_le_tsum _ fun a _ => hu0 a

omit [DecidableEq ι] in
/-- `∏_{i, a} (1 + x_{i a})² ≤ (1 + ∑_{i, a} x_{i a})^{2 |ι| n}` for nonnegative `x`. -/
theorem prod_one_add_sq_le_pow (x : ι → Fin n → ℝ) (hx : ∀ i a, 0 ≤ x i a) :
    ∏ i, ∏ a, (1 + x i a) ^ 2 ≤ (1 + ∑ i, ∑ a, x i a) ^ (2 * (Fintype.card ι * n)) := by
  have hS0 : 0 ≤ ∑ i, ∑ a, x i a :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => hx i a
  have hle : ∀ i a, x i a ≤ ∑ i, ∑ a, x i a := fun i a =>
    (Finset.single_le_sum (f := fun a => x i a) (fun a _ => hx i a) (Finset.mem_univ a)).trans
      (Finset.single_le_sum (f := fun i => ∑ a, x i a)
        (fun i _ => Finset.sum_nonneg fun a _ => hx i a) (Finset.mem_univ i))
  have hconst : ∏ _i : ι, ∏ _a : Fin n, (1 + ∑ i, ∑ a, x i a) ^ 2 =
      (1 + ∑ i, ∑ a, x i a) ^ (2 * (Fintype.card ι * n)) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
    congr 1
    ring
  rw [← hconst]
  exact Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun a _ => sq_nonneg _)
    fun i _ => Finset.prod_le_prod₀ (fun a _ => sq_nonneg _)
      fun a _ => pow_le_pow_left₀ (by linarith [hx i a]) (by linarith [hle i a]) 2

omit [DecidableEq ι] in
/-- `∑_λ (1 + ∑_{i, a} |λ_{i a}|)^{-2 |ι| n}` converges over `ℤ^{ι × n}`. -/
theorem summable_inv_one_add_sum_abs_pow :
    Summable fun lam : ι → Fin n → ℤ =>
      ((1 + ∑ i, ∑ a : Fin n, |(lam i a : ℝ)|) ^ (2 * (Fintype.card ι * n)))⁻¹ := by
  classical
  have hu0 : ∀ z : ℤ, 0 ≤ ((1 + |(z : ℝ)|) ^ 2)⁻¹ := fun z => by positivity
  have hrow : Summable fun y : Fin n → ℤ => ∏ a, ((1 + |(y a : ℝ)|) ^ 2)⁻¹ :=
    summable_prod_apply (u := fun z : ℤ => ((1 + |(z : ℝ)|) ^ 2)⁻¹) hu0
      summable_inv_one_add_abs_sq
  have hall : Summable fun lam : ι → Fin n → ℤ =>
      ∏ i, ∏ a, ((1 + |(lam i a : ℝ)|) ^ 2)⁻¹ :=
    summable_prod_apply (u := fun y : Fin n → ℤ => ∏ a, ((1 + |(y a : ℝ)|) ^ 2)⁻¹)
      (fun y => Finset.prod_nonneg fun a _ => hu0 _) hrow
  refine Summable.of_nonneg_of_le (fun lam => by positivity) (fun lam => ?_) hall
  rw [Finset.prod_congr rfl fun i _ => Finset.prod_inv_distrib _, Finset.prod_inv_distrib]
  exact inv_anti₀ (Finset.prod_pos fun i _ => Finset.prod_pos fun a _ => by positivity)
    (prod_one_add_sq_le_pow (fun i a => |(lam i a : ℝ)|) fun i a => abs_nonneg _)

/-! ### The character expansion -/

variable (ι n) in
/-- The normalizing constant `N₀ = (n!)^{|ι|} (2π)^{|ι| n}` of the Weyl orthogonality relations
on the torus. -/
def torusSchurNorm : ℂ :=
  (Nat.factorial n : ℂ) ^ Fintype.card ι * (2 * Real.pi : ℂ) ^ (Fintype.card ι * n)

omit [DecidableEq ι] in
theorem torusSchurNorm_ne_zero : torusSchurNorm ι n ≠ 0 := by
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    have : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  have hfac : (Nat.factorial n : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  exact mul_ne_zero (pow_ne_zero _ hfac) (pow_ne_zero _ hpi)

variable (p) in
/-- The coefficient `a_λ = (|W| / (c N₀)) ∫_G f · conj(χ_λ) dμG` of the torus Schur function
`s_λ` in the character expansion of the stable orbital integral of `f`. -/
def stableCharacterCoeff (μG : Measure G) (c : ℝ) (f : G → ℂ) (lam : ι → Fin n → ℤ) : ℂ :=
  (Fintype.card W : ℂ) / ((c : ℂ) * torusSchurNorm ι n) * unitaryCharacterCoeff μG f lam

variable (p) in
/-- The character expansion `θ ↦ ∑_λ a_λ s_λ(θ)` of the stable orbital integral of `f` on the
diagonal torus, summed over the families `λ` of non-increasing integral weights, with the
coefficients `a_λ = stableCharacterCoeff p μG c f λ`. -/
def stableCharacterExpansion (μG : Measure G) (c : ℝ) (f : G → ℂ) (θ : E) : ℂ :=
  ∑' lam : {lam : ι → Fin n → ℤ // ∀ i, Antitone (lam i)},
    stableCharacterCoeff p μG c f lam * torusSchurValue ι n lam θ

/-- Summable bounds for the derivatives of the terms of the character expansion, assuming the
Casimir shift and the polynomial growth of the torus Schur functions. -/
theorem exists_stableCharacterExpansion_bound (hcas : UnitaryCasimirShiftStatement ι n p)
    (hbd : TorusSchurDerivativeBoundStatement ι n) (μG : Measure G) [IsHaarMeasure μG] (c : ℝ)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) (hv : HasSmoothNonEllipticCoeffVanishing ι n p μG f) :
    ∃ v : ℕ → {lam : ι → Fin n → ℤ // ∀ i, Antitone (lam i)} → ℝ, (∀ k, Summable (v k)) ∧
      ∀ k lam θ, ‖iteratedFDeriv ℝ k
        (fun θ => stableCharacterCoeff p μG c f lam.1 * torusSchurValue ι n lam.1 θ) θ‖ ≤
          v k lam := by
  set M := 2 * (Fintype.card ι * n) with hM
  set κ : ℂ := (Fintype.card W : ℂ) / ((c : ℂ) * torusSchurNorm ι n) with hκ
  have hbd' := hbd
  choose C d hC using hbd'
  choose D hD using fun k => exists_character_decay hcas hbd μG hf hv (d k + M)
  set g : (ι → Fin n → ℤ) → ℝ := fun lam =>
    ((1 + ∑ i, ∑ a : Fin n, |(lam i a : ℝ)|) ^ M)⁻¹ with hg
  have hgs : Summable g := summable_inv_one_add_sum_abs_pow
  refine ⟨fun k lam => ‖κ‖ * max (C k) 0 * D k * g lam.1, fun k =>
    (hgs.comp_injective Subtype.val_injective).mul_left (‖κ‖ * max (C k) 0 * D k),
    fun k lam θ => ?_⟩
  set S : ℝ := ∑ i, ∑ a : Fin n, |(lam.1 i a : ℝ)| with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun a _ => abs_nonneg _
  have hpos : 0 < (1 + S) ^ M := by positivity
  set β : ℂ := unitaryCharacterCoeff μG f lam.1 with hβ
  have hdec : ‖β‖ * (1 + S) ^ d k ≤ D k * g lam.1 := by
    show ‖β‖ * (1 + S) ^ d k ≤ D k * ((1 + S) ^ M)⁻¹
    rw [le_mul_inv_iff₀ hpos, mul_assoc, ← pow_add]
    exact hD k lam.1 lam.2
  have hder : ‖iteratedFDeriv ℝ k (torusSchurValue ι n lam.1) θ‖ ≤ max (C k) 0 * (1 + S) ^ d k :=
    (hC k lam.1 lam.2 θ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  show ‖iteratedFDeriv ℝ k
    (fun θ => stableCharacterCoeff p μG c f lam.1 • torusSchurValue ι n lam.1 θ) θ‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply'
    ((contDiff_infty.1 (contDiff_torusSchurValue lam.1) k).contDiffAt)]
  calc ‖stableCharacterCoeff p μG c f lam.1 • iteratedFDeriv ℝ k (torusSchurValue ι n lam.1) θ‖
      ≤ ‖stableCharacterCoeff p μG c f lam.1‖ *
          ‖iteratedFDeriv ℝ k (torusSchurValue ι n lam.1) θ‖ := ContinuousMultilinearMap.opNorm_smul_le _ _
    _ ≤ (‖κ‖ * ‖β‖) * (max (C k) 0 * (1 + S) ^ d k) := by
        rw [stableCharacterCoeff, norm_mul]
        exact mul_le_mul_of_nonneg_left hder (by positivity)
    _ = ‖κ‖ * max (C k) 0 * (‖β‖ * (1 + S) ^ d k) := by ring
    _ ≤ ‖κ‖ * max (C k) 0 * (D k * g lam.1) :=
        mul_le_mul_of_nonneg_left hdec (by positivity)
    _ = ‖κ‖ * max (C k) 0 * D k * g lam.1 := by ring

/-- The character expansion is smooth. -/
theorem contDiff_stableCharacterExpansion (hcas : UnitaryCasimirShiftStatement ι n p)
    (hbd : TorusSchurDerivativeBoundStatement ι n) (μG : Measure G) [IsHaarMeasure μG] (c : ℝ)
    {f : G → ℂ} (hf : IsTestFunction ι n p f) (hv : HasSmoothNonEllipticCoeffVanishing ι n p μG f) :
    ContDiff ℝ ∞ (stableCharacterExpansion p μG c f) := by
  obtain ⟨v, hvs, hvb⟩ := exists_stableCharacterExpansion_bound hcas hbd μG c hf hv
  exact contDiff_tsum (fun lam => contDiff_const.mul (contDiff_torusSchurValue lam.1))
    (fun k _ => hvs k) fun k lam θ _ => hvb k lam θ

theorem stableCharacterExpansion_permute (μG : Measure G) (c : ℝ) (f : G → ℂ) (w : W) (θ : E) :
    stableCharacterExpansion p μG c f (permuteUnitaryAngles w θ) =
      stableCharacterExpansion p μG c f θ := by
  simp only [stableCharacterExpansion, torusSchurValue_permute]

theorem stableCharacterExpansion_congr (μG : Measure G) (c : ℝ) (f : G → ℂ) {θ ψ : E}
    (h : ∀ r, circlePoint (θ r) = circlePoint (ψ r)) :
    stableCharacterExpansion p μG c f θ = stableCharacterExpansion p μG c f ψ := by
  simp only [stableCharacterExpansion, torusSchurValue_congr _ h]

/-! ### Integration over the period box -/

omit [DecidableEq ι] in
theorem integrableOn_unitaryAngleBox_of_continuous {g : E → ℂ} (hg : Continuous g) :
    IntegrableOn g (unitaryAngleBox ι n) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : ι × Fin n => Set.Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  exact (hg.continuousOn.integrableOn_compact hK).mono_set
    (Set.pi_mono fun _ _ => Set.Ico_subset_Icc_self)

omit [DecidableEq ι] in
theorem measurableSet_unitaryAngleBox : MeasurableSet (unitaryAngleBox ι n) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ico

omit [DecidableEq ι] in
/-- A function of the circle coordinates that vanishes almost everywhere on the period box
vanishes almost everywhere. -/
theorem ae_eq_zero_of_ae_restrict_unitaryAngleBox {h : E → ℂ}
    (hper : ∀ θ ψ : E, (∀ r, circlePoint (θ r) = circlePoint (ψ r)) → h θ = h ψ)
    (h0 : h =ᵐ[volume.restrict (unitaryAngleBox ι n)] 0) : h =ᵐ[volume] 0 := by
  have h1 : ∀ᵐ θ ∂(volume : Measure E), θ ∈ unitaryAngleBox ι n → h θ = 0 :=
    (ae_restrict_iff' measurableSet_unitaryAngleBox).1 h0
  have h2 : ∀ k : ι × Fin n → ℤ, ∀ᵐ θ ∂(volume : Measure E),
      θ - (fun r => (k r : ℝ) * (2 * Real.pi)) ∈ unitaryAngleBox ι n →
        h (θ - fun r => (k r : ℝ) * (2 * Real.pi)) = 0 := fun k =>
    (measurePreserving_sub_right (volume : Measure E)
      (fun r => (k r : ℝ) * (2 * Real.pi))).quasiMeasurePreserving.ae h1
  filter_upwards [ae_all_iff.2 h2] with θ hθ
  have hmem : θ - (fun r => ((toIcoDiv Real.two_pi_pos 0 (θ r) : ℤ) : ℝ) * (2 * Real.pi)) ∈
      unitaryAngleBox ι n := by
    intro r _
    have hr := toIcoMod_mem_Ico' Real.two_pi_pos (θ r)
    rw [toIcoMod, zsmul_eq_mul] at hr
    exact hr
  rw [Pi.zero_apply, hper θ
    (θ - fun r => ((toIcoDiv Real.two_pi_pos 0 (θ r) : ℤ) : ℝ) * (2 * Real.pi)) fun r => ?_]
  · exact hθ (fun r => toIcoDiv Real.two_pi_pos 0 (θ r)) hmem
  · exact (circlePoint_sub_int_mul_two_pi (θ r) (toIcoDiv Real.two_pi_pos 0 (θ r))).symm

/-! ### The smooth extension -/

/-- **The stable orbital integral is the character expansion at regular angles.** Assume
statement (i) (existence of stable class measures at regular points), the Casimir shift of the
characters, and the completeness, orthogonality and polynomial growth of the torus Schur
functions. For a Haar measure `μG`, `0 < c` and a test function `f` with the smooth non-elliptic
vanishing property, `torusStableOrbital p μG c f θ = stableCharacterExpansion p μG c f θ` whenever
`V(θ) ≠ 0`. -/
theorem torusStableOrbital_eq_stableCharacterExpansion
    (hexist : UnitaryRegularStableClassMeasuresStatement ι n p)
    (hcas : UnitaryCasimirShiftStatement ι n p) (hcompl : TorusSchurCompletenessStatement ι n)
    (horth : TorusSchurOrthogonalityStatement ι n) (hbd : TorusSchurDerivativeBoundStatement ι n)
    (μG : Measure G) [IsHaarMeasure μG] {c : ℝ} (hc : 0 < c) {f : G → ℂ}
    (hf : IsTestFunction ι n p f) (hv : HasSmoothNonEllipticCoeffVanishing ι n p μG f) {θ : E}
    (hθ : V θ ≠ 0) :
    torusStableOrbital p μG c f θ = stableCharacterExpansion p μG c f θ := by
  set SO := torusStableOrbital p μG c f with hSO
  set Fx := stableCharacterExpansion p μG c f with hFx
  set box := unitaryAngleBox ι n with hbox
  set a : {lam : ι → Fin n → ℤ // ∀ i, Antitone (lam i)} → ℂ :=
    fun lam => stableCharacterCoeff p μG c f lam.1 with ha
  have hFxc : Continuous Fx := (contDiff_stableCharacterExpansion hcas hbd μG c hf hv).continuous
  have hVc : Continuous fun θ : E => ((‖V θ‖ ^ 2 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((contDiff_vandermonde (ι := ι) (n := n)).continuous.norm.pow 2)
  set h : E → ℂ := fun θ => ((‖V θ‖ ^ 2 : ℝ) : ℂ) * (SO θ - Fx θ) with hh
  have hSOi : IntegrableOn (fun θ => ((‖V θ‖ ^ 2 : ℝ) : ℂ) * SO θ) box :=
    integrableOn_vandermonde_sq_mul_torusStableOrbital hexist μG hc hf
  have hFxi : IntegrableOn (fun θ => ((‖V θ‖ ^ 2 : ℝ) : ℂ) * Fx θ) box :=
    integrableOn_unitaryAngleBox_of_continuous (hVc.mul hFxc)
  -- `h` is integrable on the box
  have hint : IntegrableOn h box := by
    have : h = fun θ => ((‖V θ‖ ^ 2 : ℝ) : ℂ) * SO θ - ((‖V θ‖ ^ 2 : ℝ) : ℂ) * Fx θ := by
      funext θ; simp only [hh, mul_sub]
    rw [this]
    exact hSOi.sub hFxi
  -- `h` is Weyl invariant
  have hW : ∀ (w : W) (θ : E), h (permuteUnitaryAngles w θ) = h θ := by
    intro w θ
    simp only [hh, norm_vandermonde_permute, hSO, torusStableOrbital_permute, hFx,
      stableCharacterExpansion_permute]
  -- the Schur coefficients of `h` vanish
  obtain ⟨v, hvs, hvb⟩ := exists_stableCharacterExpansion_bound hcas hbd μG c hf hv
  have hcoef : ∀ mu : ι → Fin n → ℤ, (∀ i, Antitone (mu i)) →
      ∫ θ in box, h θ * starRingEnd ℂ (torusSchurValue ι n mu θ) = 0 := by
    intro mu hmu
    set s : E → ℂ := fun θ => starRingEnd ℂ (torusSchurValue ι n mu θ) with hs
    have hsc : Continuous s :=
      (Complex.continuous_conj.comp (contDiff_torusSchurValue mu).continuous)
    obtain ⟨C0, d0, hC0⟩ := hbd 0
    have hsb : ∀ θ, ‖s θ‖ ≤ C0 * (1 + ∑ i, ∑ a : Fin n, |(mu i a : ℝ)|) ^ d0 := by
      intro θ
      have := hC0 mu hmu θ
      rw [norm_iteratedFDeriv_zero] at this
      simpa [hs] using this
    have hI1 : IntegrableOn (fun θ => ((‖V θ‖ ^ 2 : ℝ) : ℂ) * SO θ * s θ) box :=
      Integrable.mul_bdd hSOi hsc.aestronglyMeasurable (Eventually.of_forall hsb)
    have hI2 : IntegrableOn (fun θ => ((‖V θ‖ ^ 2 : ℝ) : ℂ) * Fx θ * s θ) box :=
      integrableOn_unitaryAngleBox_of_continuous ((hVc.mul hFxc).mul hsc)
    have hsplit : (fun θ => h θ * s θ) =
        fun θ => ((‖V θ‖ ^ 2 : ℝ) : ℂ) * SO θ * s θ - ((‖V θ‖ ^ 2 : ℝ) : ℂ) * Fx θ * s θ := by
      funext θ; simp only [hh]; ring
    have hSOcoef := setIntegral_vandermonde_sq_mul_torusStableOrbital_mul_conj hexist μG hc hf hv mu
    -- the expansion side
    set F : {lam : ι → Fin n → ℤ // ∀ i, Antitone (lam i)} → E → ℂ :=
      fun lam θ => (a lam * torusSchurValue ι n lam.1 θ) * (((‖V θ‖ ^ 2 : ℝ) : ℂ) * s θ) with hF
    have hFc : ∀ lam, Continuous (F lam) := fun lam => by
      simp only [hF]
      exact (continuous_const.mul (contDiff_torusSchurValue lam.1).continuous).mul (hVc.mul hsc)
    have hFint : ∀ lam, Integrable (F lam) (volume.restrict box) := fun lam =>
      integrableOn_unitaryAngleBox_of_continuous (hFc lam)
    set B : E → ℝ := fun θ => ‖((‖V θ‖ ^ 2 : ℝ) : ℂ) * s θ‖ with hB
    have hBint : Integrable B (volume.restrict box) :=
      (integrableOn_unitaryAngleBox_of_continuous (hVc.mul hsc)).norm
    have hFsum : Summable fun lam => ∫ θ in box, ‖F lam θ‖ := by
      refine Summable.of_nonneg_of_le (fun lam => integral_nonneg fun θ => norm_nonneg _)
        (fun lam => ?_) ((hvs 0).mul_right (∫ θ in box, B θ))
      rw [← integral_const_mul]
      refine integral_mono (hFint lam).norm (hBint.const_mul _) fun θ => ?_
      simp only [hF, hB, norm_mul (a lam * torusSchurValue ι n lam.1 θ)]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      have := hvb 0 lam θ
      rwa [norm_iteratedFDeriv_zero] at this
    have hpt : ∀ θ, ((‖V θ‖ ^ 2 : ℝ) : ℂ) * Fx θ * s θ = ∑' lam, F lam θ := by
      intro θ
      simp only [hFx, stableCharacterExpansion, hF, ha]
      rw [← tsum_mul_left, ← tsum_mul_right]
      congr 1
      funext lam
      ring
    have hExp : ∫ θ in box, ((‖V θ‖ ^ 2 : ℝ) : ℂ) * Fx θ * s θ =
        a ⟨mu, hmu⟩ * torusSchurNorm ι n := by
      simp_rw [hpt]
      rw [← integral_tsum_of_summable_integral_norm hFint hFsum]
      rw [tsum_eq_single ⟨mu, hmu⟩]
      · have : (fun θ => F ⟨mu, hmu⟩ θ) = fun θ => a ⟨mu, hmu⟩ *
            (((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusSchurValue ι n mu θ * s θ) := by
          funext θ; simp only [hF]; ring
        rw [this, integral_const_mul, horth mu mu hmu hmu, ite_eq_left rfl]
        rfl
      · intro lam hne
        have : (fun θ => F lam θ) = fun θ => a lam *
            (((‖V θ‖ ^ 2 : ℝ) : ℂ) * torusSchurValue ι n lam.1 θ * s θ) := by
          funext θ; simp only [hF]; ring
        rw [this, integral_const_mul, horth lam.1 mu lam.2 hmu,
          ite_eq_right fun heq => hne (Subtype.ext heq), mul_zero]
    rw [hsplit, integral_sub hI1 hI2, hSOcoef, hExp]
    simp only [ha, stableCharacterCoeff]
    have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc.ne'
    have hN := torusSchurNorm_ne_zero (ι := ι) (n := n)
    field_simp
    ring
  -- completeness: `h = 0` almost everywhere on the box, hence everywhere
  have hbox0 : h =ᵐ[volume.restrict box] 0 := hcompl h hint hW hcoef
  have hper : ∀ θ ψ : E, (∀ r, circlePoint (θ r) = circlePoint (ψ r)) → h θ = h ψ := by
    intro θ ψ hr
    show ((‖V θ‖ ^ 2 : ℝ) : ℂ) * (SO θ - Fx θ) = ((‖V ψ‖ ^ 2 : ℝ) : ℂ) * (SO ψ - Fx ψ)
    rw [vandermonde_congr hr, hSO, torusStableOrbital_congr p μG c f hr, hFx,
      stableCharacterExpansion_congr μG c f hr]
  have hae : h =ᵐ[volume] 0 := ae_eq_zero_of_ae_restrict_unitaryAngleBox hper hbox0
  have hU : IsOpen {θ : E | V θ ≠ 0} :=
    isOpen_ne_fun (contDiff_vandermonde (ι := ι) (n := n)).continuous continuous_const
  have hhc : ContinuousOn h {θ : E | V θ ≠ 0} :=
    hVc.continuousOn.mul
      ((contDiffOn_torusStableOrbital p c hf).continuousOn.sub hFxc.continuousOn)
  have heq := eqOn_open_of_ae_eq (ae_restrict_of_ae hae) hU hhc continuousOn_const hθ
  have hV2 : ((‖V θ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : (‖V θ‖ ^ 2 : ℝ) ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hθ)
    exact_mod_cast this
  have h0 : ((‖V θ‖ ^ 2 : ℝ) : ℂ) * (SO θ - Fx θ) = 0 := heq
  exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hV2)

/-- **Smooth extension of the stable orbital integrals on the compact Cartan subgroup**
(Shelstad 1983, Lemma 2.9.2, for `G = ∏_i U(r_i, n − r_i)` with `r_i = min(p_i, n)`), assuming
statement (i) (existence of stable class measures at regular points), the Casimir shift of the
characters, and the completeness, orthogonality and polynomial growth of the torus Schur
functions. The smooth function is the character expansion `stableCharacterExpansion`. -/
theorem unitaryStableSmoothExtensionStatement_of
    (hexist : UnitaryRegularStableClassMeasuresStatement ι n p)
    (hcas : UnitaryCasimirShiftStatement ι n p) (hcompl : TorusSchurCompletenessStatement ι n)
    (horth : TorusSchurOrthogonalityStatement ι n) (hbd : TorusSchurDerivativeBoundStatement ι n) :
    UnitaryStableSmoothExtensionStatement ι n p := by
  intro μG _ c hc f hf hvan
  have hv : HasSmoothNonEllipticCoeffVanishing ι n p μG f :=
    (hasNonEllipticCoeffVanishing hexist hc hf hvan).smooth
  refine ⟨stableCharacterExpansion p μG c f,
    contDiff_stableCharacterExpansion hcas hbd μG c hf hv, fun θ hθ M => ?_⟩
  rw [← torusStableOrbital_eq p hc hf hθ M]
  exact (torusStableOrbital_eq_stableCharacterExpansion hexist hcas hcompl horth hbd μG hc hf hv
    hθ).symm

end Langlands.RealReductive
