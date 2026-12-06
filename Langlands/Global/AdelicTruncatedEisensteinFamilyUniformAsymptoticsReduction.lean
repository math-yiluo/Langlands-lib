import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingExponents
import Langlands.Global.LocalWavePacketMainTermWeylSets
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsStatement
import Langlands.Global.AdelicTruncatedEisensteinFamilyRemainderPolyExpStatement
import Langlands.Global.AdelicTruncatedEisensteinFamilyLocallyUniformL2Statement
import Langlands.Global.AdelicTruncatedEisensteinFamilyJointMeasurabilityStatement
import Langlands.Analysis.PolynomialExponentialRemainderDecay

/-! # Truncated Eisenstein families: reduction of the uniform asymptotics

`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement` follows from three inputs:

* `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement` (Lapid 2011, §7): for one maximal
  compact `K` and a compact set `C` of pairs of full imaginary parameters with equal central
  components, the first in `DE ∩ DM` and the second in `DE' ∩ DM'`, there are one finite set `A`
  of real parts, one bound `l` and one threshold `c₀` such that, at each pair of `C` where every
  denominator of the main term is nonzero, the remainder `J(T) - M(T)` of the asymptotic formula
  agrees beyond `c₀` with a polynomial exponential in `T` whose exponent real parts lie in `A`
  and whose sum of the degrees plus one over its summands is at most `l`; the elements of `A`
  are nonzero combinations of simple roots with nonpositive coefficients, while the summands,
  degrees and exponents may vary with the pair;
* `LocalTruncatedEisensteinFamilyLocallyUniformL2Statement`: the `L²` norms of the truncations
  `Λ^T E(i e(x))` are bounded uniformly for `x` in a compact set with `i e(x) ∈ DE` and `T` in a
  compact set of sufficiently regular truncation parameters;
* `LocalTruncatedEisensteinFamilyJointMeasurabilityStatement`: for a compact set `C` with
  `i e(x) ∈ DE` on `C`, the almost everywhere strong measurability of
  `(x, q) ↦ Λ^T E(i e(x))(q)` for Lebesgue measure on `C` times the quotient measure, for every
  `T` beyond a threshold.

The remainder decays exponentially on the cone by
`Langlands.Analysis.exists_cone_decay_of_polyExp_remainder`, which needs the main term to be a
polynomial exponential with purely imaginary exponents (`re_complexParameterPairing_eq_zero` for
the parameters `Λ = wλ + w'λ̄'` of imaginary `λ`, `λ'`) and the inner product to be bounded on
compact sets of the cone (`norm_integral_mul_conj_le`).

* `localTruncatedEisensteinFamilyUniformAsymptotics_of`: the reduction. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory TensorProduct
open scoped CategoryTheory.MonObj TensorProduct CompactlySupported Classical

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces Langlands.Analysis

section Parameters

variable {F : Type} [Field F] [NumberField F]

omit [NumberField F] in
/-- A parameter with `λ̄ = -λ` pairs to purely imaginary values. -/
theorem re_complexParameterPairing_eq_zero {P : GroupScheme (Spec (CommRingCat.of F))}
    {lam : ComplexCharacterParameter F P} (h : parameterConj F P lam = -lam)
    (H : RealCharacterDual F P) : (complexParameterPairing F P lam H).re = 0 := by
  have h1 := complexParameterPairing_parameterConj lam H
  rw [h, map_neg, LinearMap.neg_apply] at h1
  have h2 := congrArg Complex.re h1
  simp only [Complex.neg_re, Complex.conj_re] at h2
  linarith

/-- For imaginary `λ = i m`, `λ' = i m'` the parameter `wλ + w'λ̄'` satisfies `Λ̄ = -Λ`. -/
theorem parameterConj_weylParameter_add_imaginary
    {P P' M M' N Q : GroupScheme (Spec (CommRingCat.of F))}
    (l : M ⟶ P) (c : N ⟶ M) (l' : M' ⟶ P') (c' : N ⟶ M') (π' : Q ⟶ N)
    (m : RealCharacterParameter F P) (m' : RealCharacterParameter F P') :
    parameterConj F Q (weylParameter l c π' (imaginaryParameter F P m) +
        weylParameter l' c' π' (parameterConj F P' (imaginaryParameter F P' m'))) =
      -(weylParameter l c π' (imaginaryParameter F P m) +
        weylParameter l' c' π' (parameterConj F P' (imaginaryParameter F P' m'))) := by
  simp only [map_add, map_neg, ← AdelicGroupPoints.weylParameter_parameterConj, parameterConj_imaginaryParameter,
    neg_neg, neg_add]

end Parameters

/-- `|∫ f ḡ| ≤ (∫ |f|² + ∫ |g|²) / 2` for square integrable `f`, `g`. -/
theorem norm_integral_mul_conj_le {α : Type*} [MeasurableSpace α] {μ₀ : Measure α}
    {f g : α → ℂ} (hf : MemLp f 2 μ₀) (hg : MemLp g 2 μ₀) {B₁ B₂ : ℝ}
    (h₁ : (∫ q, ‖f q‖ ^ 2 ∂μ₀) ≤ B₁) (h₂ : (∫ q, ‖g q‖ ^ 2 ∂μ₀) ≤ B₂) :
    ‖∫ q, f q * (starRingEnd ℂ) (g q) ∂μ₀‖ ≤ (B₁ + B₂) / 2 := by
  have hf2 : Integrable (fun q => ‖f q‖ ^ 2) μ₀ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg2 : Integrable (fun q => ‖g q‖ ^ 2) μ₀ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  calc ‖∫ q, f q * (starRingEnd ℂ) (g q) ∂μ₀‖ ≤ ∫ q, (‖f q‖ ^ 2 + ‖g q‖ ^ 2) / 2 ∂μ₀ := by
        refine norm_integral_le_of_norm_le ((hf2.add hg2).div_const 2)
          (Filter.Eventually.of_forall fun q => ?_)
        rw [norm_mul, Complex.norm_conj]
        nlinarith [sq_nonneg (‖f q‖ - ‖g q‖)]
    _ = ((∫ q, ‖f q‖ ^ 2 ∂μ₀) + ∫ q, ‖g q‖ ^ 2 ∂μ₀) / 2 := by
        rw [integral_div, integral_add hf2 hg2]
    _ ≤ (B₁ + B₂) / 2 := by linarith

/-- **Reduction of `LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`.**

The proposition follows from `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement` (which
supplies `K`), from `LocalTruncatedEisensteinFamilyLocallyUniformL2Statement` and from
`LocalTruncatedEisensteinFamilyJointMeasurabilityStatement`. The last two hold for every `K` with
the four conditions, so they apply to the `K` of the first. -/
theorem localTruncatedEisensteinFamilyUniformAsymptotics_of
    (h1 : LocalTruncatedEisensteinFamilyRemainderPolyExpStatement)
    (h2 : LocalTruncatedEisensteinFamilyLocallyUniformL2Statement)
    (h3 : LocalTruncatedEisensteinFamilyJointMeasurabilityStatement) :
    LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement := by
  intro F _ _ G _ _ T i _ ν hG hi hν
  obtain ⟨K, hKmax, hK₀', hK', hpos, hR⟩ := h1 F G T i ν hG hi hν
  refine ⟨K, hKmax, hK₀', hK', hpos, fun D hρ hK₀ hK => ⟨?_, ?_⟩⟩
  · intro N d rho hsmooth hcalc hrho π hπ μM hμM n e β hβ m c hc hcspan μ₁ hμ₁ s hs hhaar
      J q v b E DE hv hb hE hEser Ω _ w cw hw hwinj hwsurj k ψ coeff DM hψ hcoeff hint
      J' q' v' b' E' DE' hv' hb' hE' hEser' Ω' _ w' cw' hw' hwinj' hwsurj' k' ψ' coeff' DM' hψ'
      hcoeff' hint' r gen hgen C hC hCx μQ ΛE ΛE' Λ denom mainTerm
    obtain ⟨A, hA, l, c₁, hRx⟩ := hR D hρ hK₀ hK rho hsmooth hcalc hrho π hπ μM hμM n e β hβ m c
      hc hcspan μ₁ hμ₁ s hs hhaar J q v b E DE hv hb hE hEser Ω w cw hw hwinj hwsurj k ψ coeff
      DM hψ hcoeff hint J' q' v' b' E' DE' hv' hb' hE' hEser' Ω' w' cw' hw' hwinj' hwsurj' k' ψ'
      coeff' DM' hψ' hcoeff' hint' C hC hCx
    obtain ⟨c₂, hL2⟩ := h2 F G T i ν hG hi hν K hKmax hpos D hρ hK₀ hK rho hsmooth hcalc hrho μ₁
      hμ₁ J q v b E DE hv hb hE hEser (n J) (e J) (Prod.fst '' C) (hC.image continuous_fst)
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact (hCx y hy).2.1.1)
    obtain ⟨c₃, hL2'⟩ := h2 F G T i ν hG hi hν K hKmax hpos D hρ hK₀ hK rho hsmooth hcalc hrho μ₁
      hμ₁ J' q' v' b' E' DE' hv' hb' hE' hEser' (n J') (e J') (Prod.snd '' C)
      (hC.image continuous_snd)
      (fun x hx => by obtain ⟨y, hy, rfl⟩ := hx; exact (hCx y hy).2.2.1)
    have hgen' : ∀ j, ∀ α ∈ simpleFinset ν hG hi, 0 < eval T α (gen j) :=
      fun j α hα => hgen j α (by simpa using hα)
    set φ : (Fin r → ℝ) →ₗ[ℝ] V T := Fintype.linearCombination ℝ gen with hφdef
    have hφ : ∀ y, φ y = ∑ j, y j • gen j := fun y => Fintype.linearCombination_apply ℝ gen y
    have hcore := exists_cone_decay_of_polyExp_remainder (simpleFinset ν hG hi) (eval T) gen hgen'
      (fun x : (Fin (n J) → ℝ) × (Fin (n J') → ℝ) => x ∈ C ∧
        ∀ (S : ArthurTruncation.StandardIndex hG hi ν) t t',
          denom S t t' (imaginaryParameter F _ (e J x.1)) (imaginaryParameter F _ (e J' x.2)) ≠ 0)
      (fun x Tp => ∫ q, ΛE Tp (imaginaryParameter F _ (e J x.1)) q *
            (starRingEnd ℂ) (ΛE' Tp (imaginaryParameter F _ (e J' x.2)) q) ∂μQ)
      (fun x Tp => mainTerm Tp (imaginaryParameter F _ (e J x.1))
        (imaginaryParameter F _ (e J' x.2)))
      (∑ S : ArthurTruncation.StandardIndex hG hi ν, ∑ _t : Ω S, ∑ _t' : Ω' S, 1)
      ?hM A hA l c₁ ?hR (max c₂ c₃) ?hJ (max c₂ c₃)
    case hM =>
      intro x _
      refine IsPolyExpWithin.sum Finset.univ (fun S => ∑ _t : Ω S, ∑ _t' : Ω' S, 1) _
        fun S _ => ?_
      refine IsPolyExpWithin.sum Finset.univ (fun _ => ∑ _t' : Ω' S, 1) _ fun t _ => ?_
      refine IsPolyExpWithin.sum Finset.univ (fun _ => 1) _ fun t' _ => ?_
      exact isPolyExpWithin_mul_exp_mul_div
        (A := {lam : V T →ₗ[ℝ] ℂ | ∀ v, (lam v).re = 0})
        (lam := (complexParameterPairing F _ (Λ S t t' (imaginaryParameter F _ (e J x.1))
          (imaginaryParameter F _ (e J' x.2)))).comp (toCharacterDual F i ν S.roots))
        (fun Tp => re_complexParameterPairing_eq_zero
          (parameterConj_weylParameter_add_imaginary _ _ _ _ _ _ _)
          (toCharacterDual F i ν S.roots Tp)) _ _ _
    case hR =>
      rintro x ⟨hxC, hxd⟩
      obtain ⟨m', lam, d', P, hlam, hP, hd, heq⟩ := hRx x hxC hxd
      exact ⟨fun Tp => ∑ k, P k Tp * Complex.exp (lam k Tp),
        ⟨m', lam, d', P, hlam, hP, hd, fun _ => rfl⟩,
        fun Tp hTp => heq Tp fun β hβ => hTp β (by simpa using hβ)⟩
    case hJ =>
      intro U hU hUreg
      obtain ⟨B₁, hB₁⟩ := hL2 r φ U hU fun y hy β hβ => by
        rw [hφ]
        exact lt_of_le_of_lt (le_max_left _ _) (hUreg y hy β (by simpa using hβ))
      obtain ⟨B₂, hB₂⟩ := hL2' r φ U hU fun y hy β hβ => by
        rw [hφ]
        exact lt_of_le_of_lt (le_max_right _ _) (hUreg y hy β (by simpa using hβ))
      refine ⟨(B₁ + B₂) / 2, fun y hy x hx => ?_⟩
      have h₁ := hB₁ y hy x.1 ⟨x, hx.1, rfl⟩
      have h₂ := hB₂ y hy x.2 ⟨x, hx.1, rfl⟩
      rw [hφ] at h₁ h₂
      exact norm_integral_mul_conj_le h₁.1 h₂.1 h₁.2 h₂.2
    obtain ⟨δ, hδ, B, t₀, hdec⟩ := hcore
    refine ⟨δ, hδ, B, t₀, fun τ hτ0 hτt x hx => ?_⟩
    obtain ⟨hregτ, hbd⟩ := hdec τ hτ0 hτt
    obtain ⟨B₁, hB₁⟩ := hL2 r φ {τ} isCompact_singleton fun y hy β hβ => by
      rw [Set.mem_singleton_iff.mp hy, hφ]
      exact lt_of_le_of_lt (le_max_left _ _) (hregτ β (by simpa using hβ))
    obtain ⟨B₂, hB₂⟩ := hL2' r φ {τ} isCompact_singleton fun y hy β hβ => by
      rw [Set.mem_singleton_iff.mp hy, hφ]
      exact lt_of_le_of_lt (le_max_right _ _) (hregτ β (by simpa using hβ))
    have h₁ := (hB₁ τ (Set.mem_singleton τ) x.1 ⟨x, hx, rfl⟩).1
    have h₂ := (hB₂ τ (Set.mem_singleton τ) x.2 ⟨x, hx, rfl⟩).1
    rw [hφ] at h₁ h₂
    exact ⟨h₁, h₂, fun hden => hbd x ⟨hx, hden⟩⟩
  · intro N d rho hsmooth hcalc hrho μ₁ hμ₁ J q v b E DE hv hb hE hEser n e C hC hCDE μQ ΛE
    obtain ⟨c₁, hmeas⟩ := h3 F G T i ν hG hi hν K hKmax hpos D hρ hK₀ hK rho hsmooth hcalc hrho
      μ₁ hμ₁ J q v b E DE hv hb hE hEser n e C hC hCDE
    obtain ⟨c₂, hL2⟩ := h2 F G T i ν hG hi hν K hKmax hpos D hρ hK₀ hK rho hsmooth hcalc hrho
      μ₁ hμ₁ J q v b E DE hv hb hE hEser n e C hC hCDE
    refine ⟨max c₁ c₂, fun Tp hTp =>
      ⟨hmeas Tp fun β hβ => lt_of_le_of_lt (le_max_left _ _) (hTp β hβ), ?_⟩⟩
    set φ : (Fin 1 → ℝ) →ₗ[ℝ] V T := LinearMap.smulRight (LinearMap.proj 0) Tp with hφdef
    have hφ : φ (fun _ => 1) = Tp := by simp [φ]
    obtain ⟨B, hB⟩ := hL2 1 φ {fun _ => 1} isCompact_singleton fun y hy β hβ => by
      rw [Set.mem_singleton_iff.mp hy, hφ]
      exact lt_of_le_of_lt (le_max_right _ _) (hTp β hβ)
    refine ⟨B, fun x hx => ?_⟩
    have := hB (fun _ => 1) (Set.mem_singleton _) x hx
    rw [hφ] at this
    exact this

end Langlands.Global
