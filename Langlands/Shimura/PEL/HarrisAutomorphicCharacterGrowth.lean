import Langlands.Shimura.PEL.HarrisAutomorphicGroupSchemeTransport
import Langlands.Shimura.Unitary.SimilitudeAutomorphicNormOneRestriction
import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzSplitCentre
import Langlands.Shimura.PEL.HarrisTaylorCMAdelicCompactness
import Langlands.Shimura.Unitary.ClozelMultiplierNormOnPoints

/-! # Moderate growth of automorphic forms with a positive real central character -/

noncomputable section

open scoped Topology CategoryTheory.MonObj NNReal
open NumberField CategoryTheory AlgebraicGeometry

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions KottwitzReal

/-- **Continuous characters of the positive reals.** The absolute value of a continuous
character `χ₀` of the positive real scalars is `a ↦ a ^ κ = exp (κ log a)` for a real `κ`. -/
theorem exists_norm_positiveRealCharacter_eq (χ₀ : positiveRealScalars →* ℂˣ)
    (hχ : Continuous fun a : positiveRealScalars => (χ₀ a : ℂ)) :
    ∃ κ : ℝ, ∀ a : positiveRealScalars,
      ‖(χ₀ a : ℂ)‖ = Real.exp (κ * Real.log ((a : ℝˣ) : ℝ)) := by
  let ex : ℝ → positiveRealScalars := fun t =>
    ⟨Units.mk0 (Real.exp t) (Real.exp_pos t).ne', Real.exp_pos t⟩
  have hex_add (t u : ℝ) : ex (t + u) = ex t * ex u :=
    Subtype.ext (Units.ext (Real.exp_add t u))
  have hu : Continuous fun t : ℝ => Units.mk0 (Real.exp t) (Real.exp_pos t).ne' := by
    refine Units.continuous_iff.mpr ⟨Real.continuous_exp, ?_⟩
    change Continuous fun t => (Real.exp t)⁻¹
    exact Real.continuous_exp.inv₀ fun t => (Real.exp_pos t).ne'
  have hex_cont : Continuous ex := hu.subtype_mk _
  have hne (a : positiveRealScalars) : ‖(χ₀ a : ℂ)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (χ₀ a).ne_zero
  let ℓ : ℝ →+ ℝ := AddMonoidHom.mk' (fun t => Real.log ‖(χ₀ (ex t) : ℂ)‖) fun t u => by
    simp only [hex_add, _root_.map_mul, Units.val_mul, norm_mul]
    exact Real.log_mul (hne _) (hne _)
  have hℓ : Continuous ℓ :=
    ((hχ.comp hex_cont).norm).log fun t => hne _
  refine ⟨ℓ 1, fun a => ?_⟩
  have ha : ex (Real.log ((a : ℝˣ) : ℝ)) = a :=
    Subtype.ext (Units.ext (Real.exp_log a.2))
  have hlin := map_real_smul ℓ hℓ (Real.log ((a : ℝˣ) : ℝ)) 1
  rw [smul_eq_mul, smul_eq_mul, mul_one] at hlin
  change ℓ (Real.log ((a : ℝˣ) : ℝ)) = _ at hlin
  rw [mul_comm, ← hlin]
  change ‖(χ₀ a : ℂ)‖ = Real.exp (Real.log ‖(χ₀ (ex (Real.log ((a : ℝˣ) : ℝ))) : ℂ)‖)
  rw [ha, Real.exp_log (norm_pos_iff.mpr (χ₀ a).ne_zero)]

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

/-- The character of a nonzero automorphic form with positive real central character `χ₀` is
continuous. -/
theorem continuous_positiveRealCharacter {χ₀ : positiveRealScalars →* ℂˣ}
    (φ : D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀) (hφ : φ ≠ 0) :
    Continuous fun a : positiveRealScalars => (χ₀ a : ℂ) := by
  obtain ⟨p, hp⟩ : ∃ p : D.AdelicPoints, φ.1.1 p ≠ 0 := by
    by_contra h
    push Not at h
    exact hφ (Subtype.ext (Subtype.ext (funext h)))
  have heq (a : positiveRealScalars) : (χ₀ a : ℂ) =
      φ.1.1 (p.1 * scalarPoint D.rationalInvolution a.1, p.2) / φ.1.1 p := by
    rw [D.automorphicPositiveRealScalar_apply C χ₀ φ a p, mul_div_cancel_right₀ _ hp]
  have : Module.Finite ℚ A := D.finite_rat
  simp_rw [heq]
  refine Continuous.div_const ((continuous_automorphicForm D C φ.1).comp ?_) _
  exact (continuous_const.mul ((continuous_scalarPoint D.rationalInvolution).comp
    continuous_subtype_val)).prodMk continuous_const

omit [IsScalarTower E K A] in
/-- A central adelic point of the similitude group scheme with trivial finite component is
`(z_∞, 1)` with `z_∞` central in `GG(ℝ)`. -/
theorem adelicPointsContinuousEquiv_of_central {z : AdelicGroupPoints ℚ D.rationalGroupScheme}
    (hz : ∀ x, Commute z x) (hzf : AdelicGroupPoints.finite ℚ _ z = 1) :
    D.adelicPointsContinuousEquiv z =
        (D.infiniteAdelicPointsContinuousEquiv (AdelicGroupPoints.infinite ℚ _ z), 1) ∧
      D.infiniteAdelicPointsContinuousEquiv (AdelicGroupPoints.infinite ℚ _ z) ∈
        Subgroup.center (D.rationalInvolution.Points ℝ) := by
  have hz' : z = AdelicGroupPoints.ofInfinite ℚ _ (AdelicGroupPoints.infinite ℚ _ z) := by
    conv_lhs => rw [← AdelicGroupPoints.pair_projections ℚ _ z, hzf]
    rfl
  have hΨz : D.adelicPointsContinuousEquiv z =
      (D.infiniteAdelicPointsContinuousEquiv (AdelicGroupPoints.infinite ℚ _ z), 1) := by
    conv_lhs => rw [hz']
    exact adelicPointsContinuousEquiv_ofInfinite D _
  refine ⟨hΨz, Subgroup.mem_center_iff.mpr fun y => ?_⟩
  let w := AdelicGroupPoints.ofInfinite ℚ _ (D.infiniteAdelicPointsContinuousEquiv.symm y)
  have hw : D.adelicPointsContinuousEquiv w = (y, 1) := by
    rw [adelicPointsContinuousEquiv_ofInfinite, ContinuousMulEquiv.apply_symm_apply]
  have h := congrArg (fun p => (D.adelicPointsContinuousEquiv p).1) (hz w).eq
  simp only [_root_.map_mul, hΨz, hw, Prod.fst_mul] at h
  exact h.symm

omit [IsScalarTower E K A] in
/-- The square root of the multiplier norm of the adelic point `(g, 1)` is the positive
scale `√|ν(g)|` of `g`. -/
theorem sqrt_characterNorm_rationalMultiplier [IsScalarTower ℚ K A]
    (g : D.rationalInvolution.Points ℝ) :
    Real.sqrt ((AdelicGroupPoints.characterNorm ℚ D.rationalGroupScheme D.rationalMultiplier
        (D.adelicPointsContinuousEquiv.symm (g, 1)) : ℝ≥0) : ℝ) =
      ((scale D.rationalInvolution g : ℝˣ) : ℝ) := by
  have h := D.clozelMultiplierNormOnPoints_real 1 g
  change (D.clozelMultiplierNormTwist 1 (D.adelicPointsContinuousEquiv.symm (g, 1)) : ℂ) = _ at h
  rw [clozelMultiplierNormTwist, ContinuousMonoidHom.pow_apply, Units.val_pow_eq_pow_val] at h
  change (((NNReal.sqrt (AdelicGroupPoints.characterNorm ℚ D.rationalGroupScheme D.rationalMultiplier
    (D.adelicPointsContinuousEquiv.symm (g, 1)) : ℝ≥0) : ℝ) : ℂ)) ^ 1 = _ at h
  rw [Real.coe_sqrt, pow_one, pow_one] at h
  exact Complex.ofReal_injective h

local notation "GS" => D.rationalGroupScheme
local notation "Ψ" => D.adelicPointsContinuousEquiv

/-- **Moderate growth.** Let `A` be a division algebra. An automorphic form with positive real
central character `χ₀`, viewed as a function on the adelic points of the similitude group
scheme, has moderate growth with respect to every closed matrix embedding. -/
theorem hasModerateGrowthFunction_automorphicCharacterForm [IsScalarTower ℚ K A]
    (hG : IsConnectedReductive GS) (hdiv : D.IsDivision) [IsAffine (GS).X.left]
    {N : ℕ} (ρ : MatrixRepresentation GS (Fin N)) (hρ : IsClosedSubgroup ρ) (hN : 0 < N)
    {χ₀ : positiveRealScalars →* ℂˣ}
    (φ : D.automorphicCharacterForms C (D.positiveRealScalarStabilizer C) χ₀) :
    HasModerateGrowthFunction ℚ GS ρ (fun g => φ.1.1 (Ψ g)) := by
  classical
  have : Module.Finite ℚ A := D.finite_rat
  by_cases hφ : φ = 0
  · refine ⟨1, one_pos, 0, fun g => ?_⟩
    subst hφ
    simp
  obtain ⟨κ, hκ⟩ := exists_norm_positiveRealCharacter_eq χ₀
    (D.continuous_positiveRealCharacter C φ hφ)
  obtain ⟨Ω, hΩ, hcover⟩ := D.hasCompactNormOneRationalCover hG hdiv
  have := compactSpace_harrisCompactFactor D C
  let Fb : AdelicGroupPoints.normOneSubgroup ℚ GS × harrisCompactFactor D C → ℂ :=
    fun w => φ.1.1 (Ψ (w.1.val * (Ψ).symm (w.2.val, 1)))
  have hFb : Continuous Fb :=
    (continuous_automorphicForm D C φ.1).comp ((Ψ).continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul ((Ψ).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk continuous_const))))
  obtain ⟨M, hM⟩ := (hΩ.prod (isCompact_univ (X := harrisCompactFactor D C))).exists_bound_of_continuousOn
    hFb.continuousOn
  obtain ⟨C₁, hC₁, e₁, he₁⟩ := RepresentationGrowth.exists_characterNorm_le ℚ ρ hN hρ
    (Additive.ofMul D.rationalMultiplier)
  have hC₁pos : 0 < C₁ := lt_of_lt_of_le one_pos hC₁
  obtain ⟨_c, _e, hcentral⟩ :=
    RepresentationGrowth.centralNormOneHeightFactorStatement ℚ GS ρ hG hρ hN
  obtain ⟨c₀, hc₀, hc₀eq⟩ : ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ g, RepresentationGrowth.adelicHeight ℚ GS ρ g =
      c₀ * RepresentationGrowth.adelicSourceNorm ℚ GS ρ g :=
    ⟨_, pow_pos (Nat.cast_pos.mpr hN) _, RepresentationGrowth.adelicHeight_eq_scalar_mul_sourceNorm ℚ GS ρ⟩
  let t₀ : ℝ := |κ| / 2
  refine ⟨max M 1 * C₁ ^ t₀ * c₀ ^ ((e₁ : ℝ) * t₀),
    mul_pos (mul_pos (lt_max_of_lt_right one_pos) (Real.rpow_pos_of_pos hC₁pos _))
      (Real.rpow_pos_of_pos hc₀ _), (e₁ : ℝ) * t₀, fun g => ?_⟩
  show ‖φ.1.1 (Ψ g)‖ ≤ _
  obtain ⟨z, hzc, hzf, hz1, -⟩ := hcentral g
  obtain ⟨hΨz, hzcen⟩ := D.adelicPointsContinuousEquiv_of_central hzc hzf
  set y := D.infiniteAdelicPointsContinuousEquiv (AdelicGroupPoints.infinite ℚ _ z) with hy
  have hyK : y ∈ D.archimedeanCentralizer C := by
    rw [archimedeanCentralizer_eq_centralizer]
    exact Subgroup.center_le_centralizer _ hzcen
  let k₀ : harrisCompactFactor D C :=
    ⟨(normalized D.rationalInvolution y).val, normalized_mem_harrisCompactFactor D C ⟨y, hyK⟩⟩
  let s : positiveRealScalars :=
    ⟨scale D.rationalInvolution y, scale_mem_positiveRealScalars _ y⟩
  let g₁ : AdelicGroupPoints.normOneSubgroup ℚ GS := ⟨z⁻¹ * g, hz1⟩
  obtain ⟨q, hq⟩ := hcover g₁
  -- `φ(g) = χ₀(s) φ(γ z⁻¹ g k₀)` with `γ` rational and `k₀` in the compact factor
  have hdecomp : φ.1.1 (Ψ g) =
      (χ₀ s : ℂ) * Fb (AdelicGroupPoints.rationalNormOne ℚ GS q * g₁, k₀) := by
    have hFbq : Fb (AdelicGroupPoints.rationalNormOne ℚ GS q * g₁, k₀) =
        φ.1.1 ((Ψ (z⁻¹ * g)).1 * k₀.val, (Ψ (z⁻¹ * g)).2) := by
      have h := isLeftInvariantUnder_automorphicForm D C φ.1 _ ⟨q, rfl⟩
        (z⁻¹ * g * (Ψ).symm (k₀.val, 1))
      change φ.1.1 (Ψ (AdelicGroupPoints.rational ℚ GS q * (z⁻¹ * g) * (Ψ).symm (k₀.val, 1))) = _
      rw [mul_assoc]
      refine h.trans ?_
      change φ.1.1 (Ψ (z⁻¹ * g * (Ψ).symm (k₀.val, 1))) = _
      rw [_root_.map_mul, ContinuousMulEquiv.apply_symm_apply]
      exact congrArg φ.1.1 (Prod.ext rfl (mul_one _))
    rw [hFbq]
    have hg : Ψ g = ((Ψ (z⁻¹ * g)).1 * k₀.val * scalarPoint D.rationalInvolution s.1,
        (Ψ (z⁻¹ * g)).2) := by
      conv_lhs => rw [← mul_inv_cancel_left z g, _root_.map_mul, hΨz]
      refine Prod.ext ?_ (one_mul _)
      change y * (Ψ (z⁻¹ * g)).1 = _
      rw [← Subgroup.mem_center_iff.mp hzcen, mul_assoc]
      congr 1
      have hsc : k₀.val * scalarPoint D.rationalInvolution s.1 =
          scalarPoint D.rationalInvolution s.1 * k₀.val :=
        Subgroup.mem_center_iff.mp (scalarCentral D.rationalInvolution s.1).2 k₀.val
      rw [hsc]
      exact (scalarPoint_mul_normalized D.rationalInvolution y).symm
    rw [hg]
    exact D.automorphicPositiveRealScalar_apply C χ₀ φ s
      ((Ψ (z⁻¹ * g)).1 * k₀.val, (Ψ (z⁻¹ * g)).2)
  -- the central character grows polynomially
  have hscale : ‖(χ₀ s : ℂ)‖ ≤ C₁ ^ t₀ * c₀ ^ ((e₁ : ℝ) * t₀) *
      RepresentationGrowth.adelicSourceNorm ℚ GS ρ g ^ ((e₁ : ℝ) * t₀) := by
    obtain ⟨hup, hinv⟩ := he₁ g
    have hm_pos : 0 < ((AdelicGroupPoints.characterNorm ℚ GS D.rationalMultiplier g : ℝ≥0) : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))
    have hmz : ((AdelicGroupPoints.characterNorm ℚ GS D.rationalMultiplier g : ℝ≥0) : ℝ) =
        ((AdelicGroupPoints.characterNorm ℚ GS D.rationalMultiplier ((Ψ).symm (y, 1)) : ℝ≥0) : ℝ) := by
      have h1 := (AdelicGroupPoints.mem_normOneSubgroup ℚ GS _).mp hz1 D.rationalMultiplier
      rw [_root_.map_mul, _root_.map_inv, inv_mul_eq_one] at h1
      rw [← h1, ← hΨz, ContinuousMulEquiv.symm_apply_apply]
    have hs : ((s.1 : ℝˣ) : ℝ) =
        Real.sqrt ((AdelicGroupPoints.characterNorm ℚ GS D.rationalMultiplier g : ℝ≥0) : ℝ) := by
      rw [hmz, D.sqrt_characterNorm_rationalMultiplier]
    have hH := RepresentationGrowth.one_le_adelicHeight ℚ GS ρ hN g
    have hB : 1 ≤ C₁ * RepresentationGrowth.adelicHeight ℚ GS ρ g ^ e₁ :=
      one_le_mul_of_one_le_of_one_le hC₁ (one_le_pow₀ hH)
    rw [Units.val_inv_eq_inv_val, NNReal.coe_inv] at hinv
    have hlog : |Real.log ((AdelicGroupPoints.characterNorm ℚ GS D.rationalMultiplier g : ℝ≥0) : ℝ)|
        ≤ Real.log (C₁ * RepresentationGrowth.adelicHeight ℚ GS ρ g ^ e₁) := by
      rw [abs_le]
      constructor
      · rw [neg_le, ← Real.log_inv]
        exact Real.log_le_log (inv_pos.mpr hm_pos) hinv
      · exact Real.log_le_log hm_pos hup
    rw [hκ s, hs, Real.log_sqrt hm_pos.le]
    calc Real.exp (κ * (Real.log ((AdelicGroupPoints.characterNorm ℚ GS D.rationalMultiplier g :
          ℝ≥0) : ℝ) / 2))
        ≤ Real.exp (t₀ * Real.log (C₁ * RepresentationGrowth.adelicHeight ℚ GS ρ g ^ e₁)) := by
          apply Real.exp_le_exp.mpr
          refine (le_abs_self _).trans ?_
          rw [abs_mul, abs_div, abs_two]
          calc |κ| * (|Real.log ((AdelicGroupPoints.characterNorm ℚ GS D.rationalMultiplier g :
                ℝ≥0) : ℝ)| / 2)
              = t₀ * |Real.log ((AdelicGroupPoints.characterNorm ℚ GS D.rationalMultiplier g :
                ℝ≥0) : ℝ)| := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = (C₁ * RepresentationGrowth.adelicHeight ℚ GS ρ g ^ e₁) ^ t₀ := by
          rw [Real.rpow_def_of_pos (by linarith), mul_comm]
      _ = _ := by
          have hH0 : 0 ≤ RepresentationGrowth.adelicHeight ℚ GS ρ g := by linarith
          rw [Real.mul_rpow hC₁pos.le (pow_nonneg hH0 _), ← Real.rpow_natCast,
            ← Real.rpow_mul hH0, hc₀eq,
            Real.mul_rpow hc₀.le (RepresentationGrowth.adelicSourceNorm_pos ℚ GS ρ hN g).le,
            mul_assoc]
  calc ‖φ.1.1 (Ψ g)‖ =
        ‖(χ₀ s : ℂ)‖ * ‖Fb (AdelicGroupPoints.rationalNormOne ℚ GS q * g₁, k₀)‖ := by
        rw [hdecomp, norm_mul]
    _ ≤ (C₁ ^ t₀ * c₀ ^ ((e₁ : ℝ) * t₀) *
          RepresentationGrowth.adelicSourceNorm ℚ GS ρ g ^ ((e₁ : ℝ) * t₀)) * max M 1 :=
        mul_le_mul hscale ((hM _ ⟨hq, Set.mem_univ _⟩).trans (le_max_left _ _))
          (norm_nonneg _) (mul_pos (mul_pos (Real.rpow_pos_of_pos hC₁pos _)
            (Real.rpow_pos_of_pos hc₀ _)) (Real.rpow_pos_of_pos
              (RepresentationGrowth.adelicSourceNorm_pos ℚ GS ρ hN g) _)).le
    _ = _ := by ring

end Langlands.Shimura.CentralSimpleUnitaryData
