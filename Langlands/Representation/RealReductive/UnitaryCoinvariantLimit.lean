import Langlands.Representation.RealReductive.UnitaryCoinvariantShift

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Langlands.Archimedean
open scoped InnerProductSpace TensorProduct Topology ComplexConjugate

namespace Langlands.RealReductive.UnitaryCoinvariants

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w w'
variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

open ParabolicPair
open private eq_zero_of_compact_values_eq_zero isOrbitFinite_eval_one
  eq_zero_of_irreducible_orbit_inner from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs
open private eval_compact_translate from
  Langlands.Representation.RealReductive.LanglandsClassification.InducedLeadingCoefficients

variable (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

private theorem tempered_minimal (hP : P.IsMinimal) (hi : σ.IsIrreducible) (hu : σ.IsUnitary) :
    IsIrreducibleTemperedInducingRepresentation P σ := by
  let : MeasurableSpace P.zeroLevi.zeroGroup := borel _
  let : BorelSpace P.zeroLevi.zeroGroup := ⟨rfl⟩
  let := P.compactSpace_zeroLeviSubgroup hP
  let := P.zeroLevi.t2Space
  let : CompactSpace P.zeroLevi.zeroGroup := isCompact_iff_compactSpace.mp
    P.zeroLevi.isClosed_zeroGroup.isCompact
  refine ⟨hi, Measure.haar, inferInstance, fun g => hu g, ?_⟩
  intro p _ v _ w _
  exact (continuous_coefficient P.zeroLevi σ v w).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem mul_eval (ν' : P.ComplexDual) (h : P.compactInvariant)
    (F : P.normalizedInductionSmooth σ ν) (F' : P.normalizedInductionSmooth σ ν')
    (he : P.normalizedInductionEmbed σ ν' F' = inductionMul σ ν' ν h
      (P.normalizedInductionEmbed σ ν F)) :
    F'.val 1 = (h : C(R.maximalCompact, ℂ)) 1 • F.val 1 := by
  let f : C(R.maximalCompact, ℂ) := h
  have he' : P.normalizedInductionRestrict σ ν' F' =
      compactMul σ f (P.normalizedInductionRestrict σ ν F) := congrArg Subtype.val he
  have hae : (fun k : R.maximalCompact => F'.val k) =ᵐ[R.maximalCompactHaar]
      fun k => f k • F.val k := by
    refine (P.coeFn_normalizedInductionRestrict σ ν' F').symm.trans ?_
    rw [he']
    refine (coeFn_compactMul (σ := σ) f _).trans ?_
    filter_upwards [P.coeFn_normalizedInductionRestrict σ ν F] with k hk
    exact congrArg (f k • ·) hk
  exact congrFun (Measure.eq_of_ae_eq hae
    ((continuous_of_mem_normalizedInductionSmooth F'.property).comp continuous_subtype_val)
    (f.continuous.smul
      ((continuous_of_mem_normalizedInductionSmooth F.property).comp continuous_subtype_val))) 1

set_option maxHeartbeats 800000 in
private theorem translate_bounded
    (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (ha : a.val ≠ 0)
    (hb : ∀ y : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet, ∃ C : ℝ, ∀ g : G,
      ‖@inner ℂ (P.normalizedInduction σ ν).Space _ a.val
        ((P.normalizedInduction σ ν).action g y.val)‖ ≤ C) :
    ∃ F : P.normalizedInductionSmooth σ ν, F.val 1 ≠ 0 ∧
      P.normalizedInductionEmbed σ ν F ∈ harishChandraSpace R (P.normalizedInduction σ ν).toFrechet ∧
      ∀ y : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet, ∃ C : ℝ, ∀ g : G,
        ‖⟪P.normalizedInductionEmbed σ ν F, P.normalizedInductionRep σ ν g y.val⟫_ℂ‖ ≤ C := by
  obtain ⟨F, hF, hkF, _⟩ := normalizedInductionSmoothComparison 𝔸 G R P σ ν
  obtain ⟨k, hk⟩ : ∃ k : R.maximalCompact, (F a).val k ≠ 0 := by
    by_contra! hz
    have hzero := eq_zero_of_compact_values_eq_zero P σ ν (F a) hz
    exact ha (by simpa only [hzero, map_zero] using! (hF a).symm)
  let π := P.normalizedInduction σ ν
  let a' := harishChandraKAction R π.toFrechet k⁻¹ a
  refine ⟨F a', ?_, (hF a').symm ▸ a'.property, ?_⟩
  · change (F (harishChandraKAction R π.toFrechet k⁻¹ a)).val 1 ≠ 0
    rw [hkF, P.normalizedInductionTranslation_apply, mul_one, Subgroup.coe_inv, inv_inv]
    exact hk
  intro y
  obtain ⟨C,hC⟩ := hb y
  refine ⟨C, fun g => ?_⟩
  rw [hF]
  have he := normalizedInductionCompactUnitary P σ ν k⁻¹ a.val (π.action (k * g) y.val)
  change ⟪π.action ((k : G)⁻¹) a.val, (π.action ((k : G)⁻¹) * π.action (k * g)) y.val⟫_ℂ = _ at he
  rw [← map_mul, inv_mul_cancel_left] at he
  exact (congrArg norm he).trans_le (hC (k * g))

set_option maxHeartbeats 1000000 in
/-- If all normalized leading terms vanish against a fixed smooth compact-finite
section, that section must vanish at the identity. -/
private theorem eval_zero (hR : R.IsInnerType) (hData : IsLanglandsData P σ ν)
    (H : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H)
    (A : P.normalizedInductionSmooth σ ν)
    (hy : P.normalizedInductionEmbed σ ν A ∈ harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
    (hz : ∀ (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
      (m : P.zeroLeviSubgroup), Tendsto
        (fun t : ℝ => Complex.exp ((P.rho (t • H) : ℂ) - ν (t • H)) *
          ⟪P.normalizedInductionEmbed σ ν A,
            P.normalizedInductionRep σ ν ((P.splitPartExp (t • H) : G) * (m : G)) x.val⟫_ℂ)
        atTop (𝓝 0)) : A.val 1 = 0 := by
  classical
  let π := P.normalizedInduction σ ν
  let V := π.toFrechet
  let V' := (P.opposite.normalizedInduction σ ν).toFrechet
  let hHC := isHarishChandraModuleOf_harishChandra R V
  let hHC' := isHarishChandraModuleOf_harishChandra R V'
  let X := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V) hHC
  let X' := GKModule.ofRepresentation V' (harishChandraKAction R V') (harishChandraLieAction R V') hHC'
  obtain ⟨μ, hμ, _, hRay⟩ := temperedOppositeCoefficientLimit hR P σ ν hData
  obtain ⟨j, hj, hjNe, hIntegral⟩ := temperedOppositeIntertwining R hR P σ ν hData μ hμ
  change X.Space →ₗ[ℂ] X'.Space at j
  change X.IsIntertwiner X' j at hj
  choose F F' hF hF' hWeak using hIntegral
  have hb : ∃ x : X.Space, (F' x).val 1 ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x : X.Space, j x ≠ 0 := by
      by_contra! hz
      exact hjNe (LinearMap.ext hz)
    obtain ⟨k, hk⟩ : ∃ k : R.maximalCompact, (F' x).val k ≠ 0 := by
      by_contra! hz
      have hzero := eq_zero_of_compact_values_eq_zero P.opposite σ ν (F' x) hz
      apply hx
      apply Subtype.ext
      simpa only [hzero, map_zero] using! (hF' x).symm
    refine ⟨X.compactAction k⁻¹ x, ?_⟩
    have hAction : P.opposite.normalizedInductionEmbed σ ν (F' (X.compactAction k⁻¹ x)) =
        V'.action (k⁻¹ : R.maximalCompact) (P.opposite.normalizedInductionEmbed σ ν (F' x)) := by
      rw [hF', hj.1, hF']
      exact hHC'.1 k⁻¹ (j x)
    have hEval := eval_compact_translate P.opposite σ ν _ _ k⁻¹ hAction
    change (F' (X.compactAction k⁻¹ x)).val 1 ≠ 0
    rw [hEval, Subgroup.coe_inv, inv_inv]
    exact hk
  obtain ⟨x, hx'⟩ := hb
  refine eq_zero_of_irreducible_orbit_inner σ hData.1.1 hx' (fun m => ?_)
  have hx : P.normalizedInductionEmbed σ ν (F x) ∈ harishChandraSpace R V :=
    (hF x).symm ▸ x.property
  have hCov : (F' x).val ((m : G)⁻¹) = σ.action m ((F' x).val 1) := by
    have h := ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth (F' x).property 1
      (m⁻¹ : P.zeroLeviSubgroup) (m⁻¹).property
    change (F' x).val (1 * (m : G)⁻¹) = σ.action (m⁻¹)⁻¹ ((F' x).val 1) at h
    simpa only [one_mul, inv_inv] using h
  have hPairing := (hWeak x ((m : G)⁻¹) (A.val 1)
    (isOrbitFinite_eval_one P σ ν A hy)).2
  have hTend := (hRay (F x) A hx hy m H hH).2
  refine tendsto_nhds_unique ?_ (hz x m)
  simpa only [hF x, ← hPairing, hCov] using! hTend

private theorem decay (μ : P.ComplexDual) (H : P.splitPart) (hlt : P.rho H < (ν H).re)
    (f : ℝ → ℂ) (C : ℝ) (hb : ∀ t : ℝ, ‖Complex.exp (-μ (t • H)) * f t‖ ≤ C) :
    Tendsto (fun t : ℝ => Complex.exp ((P.rho (t • H) : ℂ) - (ν + μ) (t • H)) * f t)
      atTop (𝓝 0) := by
  have hdecay : Tendsto (fun t : ℝ => Real.exp (t * (P.rho H - (ν H).re)) * C) atTop (𝓝 0) := by
    simpa only [zero_mul, Function.comp_apply, id_eq] using
      (Real.tendsto_exp_atBot.comp
        (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hlt))).mul_const C
  refine squeeze_zero_norm (fun t => ?_) hdecay
  have he : (P.rho (t • H) : ℂ) - (ν + μ) (t • H) =
      ((P.rho (t • H) : ℂ) - ν (t • H)) + -μ (t • H) := by
    change _ - (ν _ + μ _) = _
    abel
  rw [he, Complex.exp_add, mul_assoc, norm_mul, Complex.norm_exp, Complex.sub_re, Complex.ofReal_re,
    map_smul, map_smul, Complex.smul_re, smul_eq_mul, smul_eq_mul, ← mul_sub]
  exact mul_le_mul_of_nonneg_left (hb t) (Real.exp_pos _).le

set_option maxHeartbeats 1000000 in
/-- Boundedness against one nonzero compact-finite vector bounds the real
part of the exponent on every open positive ray. -/
theorem bound_open [FiniteDimensional ℂ σ.Space] (hR : R.IsInnerType) (hP : P.IsMinimal)
    (hi : σ.IsIrreducible) (hu : σ.IsUnitary)
    (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (ha : a.val ≠ 0)
    (hb : ∀ y : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet, ∃ C : ℝ, ∀ g : G,
      ‖@inner ℂ (P.normalizedInduction σ ν).Space _ a.val
        ((P.normalizedInduction σ ν).action g y.val)‖ ≤ C)
    (H : P.splitPart) (hH : ∀ α ∈ P.positiveRoots, 0 < α H) : (ν H).re ≤ P.rho H := by
  by_contra! hlt
  obtain ⟨F, hn, hF, hbound⟩ := translate_bounded σ ν a ha hb
  obtain ⟨μ, h, hpos, h1, hmul, hcoeff⟩ := shift_exists σ hP ν
  let A := P.normalizedInductionEmbed σ ν F
  let a' : harishChandraSpace R (P.normalizedInduction σ (ν + μ)).toFrechet :=
    ⟨inductionMul σ (ν + μ) ν h A, hmul _ _ _ hF⟩
  obtain ⟨S, hS, _, _⟩ := normalizedInductionSmoothComparison 𝔸 G R P σ (ν + μ)
  have he : P.normalizedInductionEmbed σ (ν + μ) (S a') = inductionMul σ (ν + μ) ν h A := hS a'
  have hn' : (S a').val 1 ≠ 0 := by
    rw [mul_eval σ ν (ν + μ) h F (S a') he]
    exact smul_ne_zero h1 hn
  apply hn'
  refine eval_zero σ (ν + μ) hR ⟨tempered_minimal σ hP hi hu, hpos⟩ H hH (S a')
    ((hS a').symm ▸ a'.property) ?_
  intro x m
  obtain ⟨C,hC⟩ := hbound ⟨inductionMul σ ν (ν + μ) h x.val, hmul _ _ _ x.property⟩
  refine decay ν μ H hlt (fun t => ⟪P.normalizedInductionEmbed σ (ν + μ) (S a'),
    P.normalizedInductionRep σ (ν + μ) ((P.splitPartExp (t • H) : G) * (m : G)) x.val⟫_ℂ) C ?_
  intro t
  rw [he, ← hcoeff (t • H) m A x.val]
  exact hC _

end Langlands.RealReductive.UnitaryCoinvariants
