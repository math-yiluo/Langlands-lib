import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLDiagonal
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLHarishChandra
import Langlands.Representation.RealReductive.CoefficientRayDecay
import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.InnerTypeConnectedProof
import Langlands.Representation.RealReductive.Instances.GLRealConnectedRealPointsProof
import Langlands.Representation.RealReductive.Instances.GLComplexConnectedRealPointsProof

/-! # Exponential rates of tempered GL coefficients -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Filter MeasureTheory
open scoped Matrix.Norms.Operator InnerProductSpace _root_.Topology
attribute [local instance 100] LieRing.ofAssociativeRing

universe w

section Coefficients

variable {A G : Type} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (hR : R.IsInnerType)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
  (π : HilbertRepresentation.{0,w} G) (hi : π.IsIrreducible) (hu : π.IsUnitary)
  (ht : IsTempered R π μ)

include hR hi hu ht in
/-- Decay of a compact-finite coefficient in a direction of positive half-sum. -/
theorem tempered_coefficient_decay {P : ParabolicPair R} (hP : P.IsMinimal)
    {H : P.splitPart} (hρ : 0 < P.rho H) {p : ℝ} (hp : 2 < p)
    {x y : π.Space}
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact)
    (hy : y ∈ kFiniteVectors (linearRepresentation π.action) R.maximalCompact) :
    Tendsto (fun t : ℝ => Real.exp (2 / p * P.rho H * t) *
      ‖⟪x, π.action (P.splitPartExp (t • H)) y⟫_ℂ‖) atTop (𝓝 0) := by
  let f : G → ℂ := fun g => ⟪x, π.action g y⟫_ℂ
  have hf : Continuous f := continuous_const.inner
    (π.continuous_action.comp (continuous_id.prodMk continuous_const))
  have ha : IsAdmissibleLC π.toFrechet.action R.maximalCompact :=
    R.isAdmissible_of_isIrreducible_isUnitary π hi hu
  obtain ⟨⟨ω, hω, hωπ⟩, hZ⟩ := irreducibleAdmissibleCharacters A G R π.toFrechet hi ha
  let j := Subgroup.inclusion (R.splitComponent_le_center hR)
  let χ := ω.comp j
  have hχ (a : R.splitComponent) (v : π.Space) : π.action (a : G) v = (χ a : ℂ) • v :=
    hωπ (j a) v
  have hn (a : R.splitComponent) : ‖(χ a : ℂ)‖ = 1 := by
    have : Nontrivial π.Space := hi.1
    obtain ⟨v, hv⟩ := exists_ne (0 : π.Space)
    have he : ‖π.action (a : G) v‖ = ‖v‖ :=
      (LinearMap.norm_map_iff_inner_map_map (π.action (a : G)).toLinearMap).2 (hu _) v
    rw [hχ, norm_smul] at he
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hv) (he.trans (one_mul _).symm)
  have hmul (a : R.splitComponent) (g : G) : f (a.val * g) = (χ a : ℂ) * f g := by
    unfold f
    rw [map_mul, mul_apply_eq_comp, hχ, inner_smul_right]
  obtain ⟨ρ, dπ, hHC⟩ := harishChandraModuleExists A G R π.toFrechet
  let Y : harishChandraSpace R π.toFrechet :=
    ⟨y, (harishChandraSpace_eq_kFiniteVectors R π.toFrechet ha).symm ▸ hy⟩
  have hY := isEnvelopingCenterFinite_of_hasInfinitesimalCharacter R dπ
    ((hZ ρ dπ hHC).1 hR) Y
  let ℓ : StrongDual ℂ π.Space := innerSL ℂ x
  have hfZ : IsEnvelopingCenterFiniteFunction R f :=
    isEnvelopingCenterFiniteFunction_coefficient π.toFrechet dπ hHC.2.1 ℓ Y hY
  have hdec := ParabolicPair.tendsto_exp_mul_norm_coefficient μ hR hP hf hfZ
    (isKBifiniteFunction_coefficient π ht.1 x y hx hy) (by linarith : 1 ≤ p)
    (ht.2 p hp x hx y hy) ⟨χ, hω.comp (continuous_subtype_val.subtype_mk _), hn, hmul⟩ hρ 1 1 0
  simpa only [zero_add, one_mul, mul_one] using hdec

end Coefficients

section Diagonal

variable {F : Type} [RCLike F] {n : ℕ}

/-- Ray of positive diagonal matrices with prescribed logarithmic rates. -/
def diagonalRay (F : Type) [RCLike F] (d : Fin n → ℝ) (t : ℝ) : GeneralLinear n F :=
  generalLinearRealExp F n (realDiagonal F n d) t

theorem diagonalRay_val (F : Type) [RCLike F] (d : Fin n → ℝ) (t : ℝ) :
    (diagonalRay F d t).val = Matrix.diagonal (fun i => (Real.exp (t * d i) : F)) := by
  change NormedSpace.exp (t • realDiagonal F n d) = _
  rw [← map_smul]
  change NormedSpace.exp (Matrix.diagonal (fun i => (↑(t * d i) : F))) = _
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, Real.exp_eq_exp_ℝ]
  exact (NormedSpace.map_exp (algebraMap ℝ F) (continuous_algebraMap ℝ F) (t * d i)).symm

variable [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) F)]
    (R : RealReductiveGroup (Matrix (Fin n) (Fin n) F) (GeneralLinear n F))
    (hU : R.toUnits = MonoidHom.id _)
    (hd : ∀ X, R.dagger X = star X)

local notation "P" => diagonalPair R hU hd

theorem splitPartExp_diagonalVector (d : Fin n → ℝ) (t : ℝ) :
    ((P).splitPartExp (t • diagonalVector R hU hd d) : GeneralLinear n F) =
      diagonalRay F d t := by
  rw [ParabolicPair.coe_splitPartExp]
  apply Units.ext
  have h := R.coe_toUnits_exp ⟨_, (P).splitPart_le (t • diagonalVector R hU hd d).property⟩
  rw [hU] at h
  exact h

/-- Some sequence tending to infinity detects at least the exponential rate `s`. -/
def HasExponentialLowerBound (f : ℝ → ℂ) (s : ℝ) : Prop :=
  ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ ∃ ε : ℝ, 0 < ε ∧
    ∀ᶠ m in atTop, ε * Real.exp (s * t m) ≤ ‖f (t m)‖

private theorem rate_le {f : ℝ → ℂ} {s r : ℝ} (hl : HasExponentialLowerBound f s)
    (hu : ∃ C : ℝ, ∀ᶠ t : ℝ in atTop, Real.exp (r * t) * ‖f t‖ ≤ C) : s ≤ -r := by
  obtain ⟨t, ht, ε, hε, hl⟩ := hl
  obtain ⟨C, hC⟩ := hu
  by_contra! h
  have ht' : Tendsto (fun m => ε * Real.exp ((s + r) * t m)) atTop atTop :=
    (Real.tendsto_exp_atTop.comp (ht.const_mul_atTop (by linarith : 0 < s + r))).const_mul_atTop hε
  obtain ⟨m, hm, hm', hm''⟩ := (hl.and ((ht.eventually hC).and (ht'.eventually (eventually_gt_atTop C)))).exists
  apply hm''.not_ge
  rw [add_mul, Real.exp_add, ← mul_assoc, mul_comm _ (Real.exp (r * t m))]
  exact (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans hm'

variable (hR : R.IsInnerType) (hK : R.maximalCompact = unitaryCompact F n)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (π : HilbertRepresentation.{0,w} (GeneralLinear n F))
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (ht : IsTempered R π μ)
    {x y : π.Space}
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) (unitaryCompact F n))
    (hy : y ∈ kFiniteVectors (linearRepresentation π.action) (unitaryCompact F n))
    {d : Fin n → ℝ} {s : ℝ}

include hU hd hR hK hi hu ht hx hy in
/-- A lower bound along any diagonal ray has rate at most minus the lower
triangular half-sum, including the root multiplicity. -/
theorem tempered_diagonal_rate
    (hl : HasExponentialLowerBound (fun t => ⟪x, π.action (diagonalRay F d t) y⟫_ℂ) s) :
    s ≤ -((Module.finrank ℝ F : ℝ) * diagonalRho d) := by
  rw [← diagonalPair_rho R hU hd]
  let H := diagonalVector R hU hd d
  by_cases hρ : 0 < (P).rho H
  · have htwo : (2 : ℝ) ≠ 0 := by norm_num
    have hc : ContinuousAt (fun p : ℝ => -(2 / p * (P).rho H)) 2 := by fun_prop
    have hlim : Tendsto (fun p : ℝ => -(2 / p * (P).rho H)) (𝓝[>] 2) (𝓝 (-(P).rho H)) := by
      convert hc.continuousWithinAt.tendsto using 2
      norm_num
    apply ge_of_tendsto hlim
    filter_upwards [eventually_mem_nhdsWithin (a := (2 : ℝ)) (s := Set.Ioi 2)] with p hp
    have hdec := tempered_coefficient_decay hR μ π hi hu ht (diagonalPair_minimal R hU hd)
      hρ (Set.mem_Ioi.mp hp) (hK.symm ▸ hx) (hK.symm ▸ hy)
    refine rate_le hl ⟨1, ?_⟩
    simpa only [H, splitPartExp_diagonalVector] using hdec.eventually (ge_mem_nhds zero_lt_one)
  · apply le_trans _ (neg_nonneg.mpr (le_of_not_gt hρ))
    suffices s ≤ -(0 : ℝ) by simpa
    refine rate_le hl ⟨‖x‖ * ‖y‖, Eventually.of_forall fun t => ?_⟩
    simp only [zero_mul, Real.exp_zero, one_mul]
    apply (norm_inner_le_norm _ _).trans
    exact (congrArg (‖x‖ * ·)
      ((LinearMap.norm_map_iff_inner_map_map (π.action (diagonalRay F d t)).toLinearMap).2
        (hu _) y)).le

include hU hd hR hK hi hu ht hx hy in
theorem tempered_diagonal_inv_rate
    (hl : HasExponentialLowerBound (fun t => ⟪x, π.action (diagonalRay F d t)⁻¹ y⟫_ℂ) s) :
    s ≤ -((Module.finrank ℝ F : ℝ) * diagonalRho d) := by
  apply tempered_diagonal_rate R hU hd hR hK μ π hi hu ht hy hx
  obtain ⟨t, ht', ε, hε, hl⟩ := hl
  refine ⟨t, ht', ε, hε, ?_⟩
  filter_upwards [hl] with m hm
  have he (g : GeneralLinear n F) : ⟪x, π.action g⁻¹ y⟫_ℂ = ⟪π.action g x, y⟫_ℂ := by
    rw [← hu g x (π.action g⁻¹ y)]
    congr 1
    change (π.action g * π.action g⁻¹) y = y
    rw [← map_mul, mul_inv_cancel, map_one]
    rfl
  rwa [he, norm_inner_symm] at hm

end Diagonal

variable {n : ℕ}

theorem real_tempered_diagonal_inv_rate
    [MeasurableSpace (glReal n).zeroGroup] [BorelSpace (glReal n).zeroGroup]
    (μ : Measure (glReal n).zeroGroup) [μ.IsHaarMeasure]
    (π : HilbertRepresentation.{0,w} (GeneralLinear n ℝ))
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (ht : IsTempered (glReal n) π μ)
    {x y : π.Space}
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) (unitaryCompact ℝ n))
    (hy : y ∈ kFiniteVectors (linearRepresentation π.action) (unitaryCompact ℝ n))
    {d : Fin n → ℝ} {s : ℝ}
    (hl : HasExponentialLowerBound (fun t => ⟪x, π.action (diagonalRay ℝ d t)⁻¹ y⟫_ℂ) s) :
    s ≤ -diagonalRho d := by
  have hR := connectedRealPointsInnerType _ _ (glReal n) (glRealConnectedRealPoints n)
  simpa using tempered_diagonal_inv_rate (glReal n) rfl (fun _ => rfl) hR
    (glReal_maximalCompact n) μ π hi hu ht hx hy hl

theorem complex_tempered_diagonal_inv_rate
    [MeasurableSpace (glComplex n).zeroGroup] [BorelSpace (glComplex n).zeroGroup]
    (μ : Measure (glComplex n).zeroGroup) [μ.IsHaarMeasure]
    (π : HilbertRepresentation.{0,w} (GeneralLinear n ℂ))
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (ht : IsTempered (glComplex n) π μ)
    {x y : π.Space}
    (hx : x ∈ kFiniteVectors (linearRepresentation π.action) (unitaryCompact ℂ n))
    (hy : y ∈ kFiniteVectors (linearRepresentation π.action) (unitaryCompact ℂ n))
    {d : Fin n → ℝ} {s : ℝ}
    (hl : HasExponentialLowerBound (fun t => ⟪x, π.action (diagonalRay ℂ d t)⁻¹ y⟫_ℂ) s) :
    s ≤ -(2 * diagonalRho d) := by
  have hR := connectedRealPointsInnerType _ _ (glComplex n) (glComplexConnectedRealPoints n)
  simpa [Complex.finrank_real_complex] using tempered_diagonal_inv_rate (glComplex n) rfl
    (fun _ => rfl) hR (glComplex_maximalCompact n) μ π hi hu ht hx hy hl

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
