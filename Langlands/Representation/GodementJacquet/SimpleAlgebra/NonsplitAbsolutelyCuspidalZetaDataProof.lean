import Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitAbsolutelyCuspidalZetaDataStatement
import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaScalarEquation
import Langlands.Representation.RankinSelberg.PairFactors

/-! # Zeta data of absolutely cuspidal representations of a non-split simple algebra -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set _root_.Topology
open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis Langlands.RankinSelberg
open Langlands.LocalFactor

section Coefficients

universe u

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  {B : Type u} [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B]
  [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] {n : ℕ}
  [TopologicalSpace B] [IsTopologicalRing B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ] {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [IsTopologicalRing B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
private theorem inverse_coefficient_nonunit (ρ : Representation ℂ Bˣ V)
    {f : B → ℂ} (hf : f ∈ simpleCoefficients ρ) (x : B) (hx : ¬ IsUnit x) :
    f (Ring.inverse x) = 0 := by
  rw [Ring.inverse_non_unit _ hx]
  exact hf.2 0 (by simp)

private theorem exists_reference_test (hn : Module.finrank F.Carrier B = n ^ 2)
    (μ : Measure B) [μ.IsAddHaarMeasure] (ρ : Representation ℂ Bˣ V)
    (hρ : IsSmooth ρ) (hi : ρ.IsIrreducible) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B],
      ∃ (Φ : SchwartzBruhat B) (f : B → ℂ), f ∈ simpleCoefficients ρ ∧
        (∀ s, simpleZetaIntegral T.normalizedAbs n μ Φ f s = 1) ∧
        (∀ s, simpleZetaIntegral T.normalizedAbs n μ Φ (fun x => f (Ring.inverse x)) s = 1) := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _
  let : ρ.IsIrreducible := hi
  have : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Bˣ) ρ.asModule
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hcofinal (K : OpenSubgroup Bˣ) : ∃ L : OpenSubgroup Bˣ, IsCompact (L : Set Bˣ) ∧ L ≤ K :=
    simpleUnit_compactOpen_cofinal T K
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : SmoothDual ρ, ℓ.val v ≠ 0 := by
    by_contra! h
    apply hv
    apply eq_of_smoothDual_eval_eq ρ hρ hcofinal
    intro ℓ
    rw [h ℓ, map_zero]
  let ℓ₀ : SmoothDual ρ := (ℓ.val v)⁻¹ • ℓ
  have hℓ₀ : ℓ₀.val v = 1 := inv_mul_cancel₀ hℓ
  obtain ⟨K, hKv⟩ := hρ v
  obtain ⟨L, hL, hLK⟩ := hcofinal (K ⊓ simpleNormKernel T hn)
  have horder (g : Bˣ) (hg : g ∈ L) : simpleNormOrder T n g = 0 :=
    (mem_simpleNormKernel T hn g).mp (hLK hg).2
  have hvL (g : Bˣ) (hg : g ∈ L) : ρ g v = v := hKv ⟨g, (hLK hg).1⟩
  let η := simpleUnitHaar T μ
  have : η.IsHaarMeasure := simpleUnitHaar_isHaarMeasure T μ
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier) (A := B)
  let Φ := normalizedSubgroupTest η hval L hL
  let f := simpleCoefficient ρ ℓ₀ v
  have hf := simpleCoefficient_mem ρ hρ ℓ₀ v
  have hvtest (g : Bˣ) (hg : g ∈ L) : f (g : B) = 1 := by
    rw [show f (g : B) = ℓ₀.val (ρ g v) from simpleCoefficient_unit ρ ℓ₀ v g, hvL g hg, hℓ₀]
  refine ⟨Φ, f, hf, fun s => ?_, fun s => ?_⟩
  · rw [simpleZetaIntegral_eq_unitIntegral T hn μ Φ f hf.2 s]
    simpa only [unitMellinTest, mul_assoc, mul_comm (simpleWeight T n _ s)] using
      integral_normalizedSubgroupTest T η hval L hL horder (fun g => f (g : B)) 1 hvtest s
  · rw [simpleZetaIntegral_eq_unitIntegral T hn μ Φ _ (inverse_coefficient_nonunit ρ hf) s]
    simp_rw [Ring.inverse_unit]
    simpa only [unitMellinTest, mul_assoc, mul_comm (simpleWeight T n _ s)] using
      integral_normalizedSubgroupTest T η hval L hL horder (fun g => f (g⁻¹ : Bˣ).val)
        1 (fun g hg => hvtest g⁻¹ (L.inv_mem hg)) s

omit [IsTopologicalRing B] [T2Space B] in
private theorem zeta_scalar_on_coefficients (hn : Module.finrank F.Carrier B = n ^ 2)
    (μ : Measure B) (ρ : Representation ℂ Bˣ V) (s : ℂ)
    (hconv : ∀ f ∈ simpleCoefficients ρ,
      UnitMellinConverges T (simpleUnitHaar T μ) n (fun g => f (g : B)) s ∧
      UnitMellinConverges T (simpleUnitHaar T μ) n (fun g : Bˣ => f (g⁻¹ : Bˣ).val) (n - s))
    (Φhat : SchwartzBruhat B → SchwartzBruhat B) (P Q : SchwartzBruhat B → Module.End ℂ V)
    (hPQ : HasZetaActionPair T n μ ρ s (fun Φ => Φhat Φ) P Q)
    (c : ℂ) (hc : ∀ Φ, Q Φ = c • P Φ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B] (Φ : SchwartzBruhat B), ∀ f ∈ simpleCoefficients ρ,
      simpleZetaIntegral T.normalizedAbs n μ (Φhat Φ) (fun x => f (Ring.inverse x)) (n - s) =
        c * simpleZetaIntegral T.normalizedAbs n μ Φ f s := by
  let := T.topology
  intro _ Φ f hf
  let η := simpleUnitHaar T μ
  let M := unitMellinTest T n Φ s
  let N := unitMellinTest T n (Φhat Φ) (n - s)
  have hi (b : Bˣ → ℂ) (hb : b ∈ biSmoothMatrixCoefficients ρ) :
      Integrable (fun g => M g * b g) η ∧ Integrable (fun g => N g * b g⁻¹) η := by
    have hb' : extendUnitFunction b ∈ simpleCoefficients ρ := by
      refine ⟨?_, fun _ hx => extendUnitFunction_nonunit _ hx⟩
      simpa only [extendUnitFunction_unit] using hb
    obtain ⟨h₁, h₂⟩ := hconv _ hb'
    exact ⟨by simpa only [M, unitMellinTest, extendUnitFunction_unit, mul_assoc,
      mul_comm (simpleWeight T n _ s)] using h₁ Φ,
      by simpa only [N, unitMellinTest, extendUnitFunction_unit, mul_assoc,
        mul_comm (simpleWeight T n _ (n - s))] using h₂ (Φhat Φ)⟩
  have he (b : Bˣ → ℂ) (hb : b ∈ biSmoothMatrixCoefficients ρ) :
      (∫ g, N g * b g⁻¹ ∂η) = c * (∫ g, M g * b g ∂η) := by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨ℓ, v, rfl⟩ := hb
      change (∫ g, N g * ℓ.val (ρ g⁻¹ v.val) ∂η) = c * (∫ g, M g * ℓ.val (ρ g v.val) ∂η)
      have hP := hPQ.1 Φ ℓ v.val
      simp only [id_eq] at hP
      rw [← hPQ.2.1 Φ ℓ v.val, ← hP, hc Φ, LinearMap.smul_apply, map_smul, smul_eq_mul]
    | zero => simp
    | add b d hb hd hbe hde =>
      simp only [Pi.add_apply, mul_add, integral_add (hi b hb).1 (hi d hd).1,
        integral_add (hi b hb).2 (hi d hd).2, hbe, hde]
    | smul a b _ hbe =>
      change (∫ g, N g * (a * b g⁻¹) ∂η) = c * (∫ g, M g * (a * b g) ∂η)
      have hN (g : Bˣ) : N g * (a * b g⁻¹) = a * (N g * b g⁻¹) := by ring
      have hM (g : Bˣ) : M g * (a * b g) = a * (M g * b g) := by ring
      simp only [hN, hM, integral_const_mul, hbe]
      ring
  rw [simpleZetaIntegral_eq_unitIntegral T hn μ (Φhat Φ) _ (inverse_coefficient_nonunit ρ hf),
    simpleZetaIntegral_eq_unitIntegral T hn μ Φ f hf.2]
  simpa only [M, N, unitMellinTest, mul_assoc, mul_comm (simpleWeight T n _ s),
    mul_comm (simpleWeight T n _ (n - s)), Ring.inverse_unit] using he (fun g => f (g : B)) hf.1

end Coefficients

private theorem simpleZetaShift_reflection (n : ℕ) (s : ℂ) :
    (n : ℂ) - (s + simpleZetaShift n) = 1 - s + simpleZetaShift n := by
  unfold simpleZetaShift
  ring

private theorem gamma_equation_of_strip {q : ℕ} (hq : 1 < q) {a b : ℝ} (hab : a < b)
    (δ : ℂˣ) (hδ : (δ : ℂ) = (q : ℂ)⁻¹) (G R R' : RatFunc ℂ)
    (hstrip : ∀ s : ℂ, a < s.re → s.re < b →
      RationalEvaluation.RegularAt G (spectralPoint q s) ∧
      RationalEvaluation.RegularAt R (spectralPoint q s) ∧
      RationalEvaluation.RegularAt R' (spectralPoint q (1 - s)) ∧
      RatFunc.eval (RingHom.id ℂ) (spectralPoint q (1 - s)) R' =
        RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) G *
          RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) R) :
    GammaFunctionalEquation q 1 0 G R R' := by
  have href (s : ℂ) : (δ : ℂ) / spectralPoint q s = spectralPoint q (1 - s) := by
    rw [hδ, spectralPoint_one_sub hq]
  let U := (fun t : ℝ => spectralPoint q (t : ℂ)) '' Ioo a b
  have hU : U.Infinite := (Set.Ioo_infinite hab).image (spectralPoint_ofReal_injective hq).injOn
  have hp (s : ℝ) (hs : s ∈ Ioo a b) :
      RationalEvaluation.RegularAt (RationalReflection.subst δ R') (spectralPoint q (s : ℂ)) ∧
      RationalEvaluation.RegularAt (G * R) (spectralPoint q (s : ℂ)) ∧
      RatFunc.eval (RingHom.id ℂ) (spectralPoint q (s : ℂ)) (RationalReflection.subst δ R') =
        RatFunc.eval (RingHom.id ℂ) (spectralPoint q (s : ℂ)) (G * R) := by
    obtain ⟨hG, hR, hR', he⟩ := hstrip s (by simpa only [Complex.ofReal_re] using hs.1)
      (by simpa only [Complex.ofReal_re] using hs.2)
    have hz := spectralPoint_ne_zero hq (s : ℂ)
    have hR'' : RationalEvaluation.RegularAt R' ((δ : ℂ) / spectralPoint q (s : ℂ)) :=
      (href _).symm ▸ hR'
    exact ⟨RationalEvaluation.regular_subst δ hz hR'', hG.mul hR, by
      rwa [RationalEvaluation.eval_subst δ hz hR'', href, RationalEvaluation.eval_mul hG hR]⟩
  have heq : RationalReflection.subst δ R' = G * R := by
    apply rationalFunction_eq_of_infinite_eval_eq _ _ U hU
    · rintro _ ⟨s, hs, rfl⟩; exact (hp s hs).1
    · rintro _ ⟨s, hs, rfl⟩; exact (hp s hs).2.1
    · rintro _ ⟨s, hs, rfl⟩; exact (hp s hs).2.2
  intro s hR hR' hG
  have hR'' : RationalEvaluation.RegularAt R' ((δ : ℂ) / spectralPoint q s) :=
    (href s).symm ▸ hR'
  simp only [pow_zero, one_mul]
  rw [← href, ← RationalEvaluation.eval_subst δ (spectralPoint_ne_zero hq s) hR'', heq,
    RationalEvaluation.eval_mul hG hR]

/-- The absolutely cuspidal zeta data of Godement–Jacquet for non-split simple algebras. -/
theorem nonsplitAbsolutelyCuspidalZetaData : NonsplitAbsolutelyCuspidalZetaDataStatement := by
  intro p hp F T n B _ _ _ hcentral hsimple hn _ ψ V _ _ ρ ha hi hc
  let : Algebra.IsCentral F.Carrier B := hcentral
  let : IsSimpleRing B := hsimple
  let := T.topology
  let : TopologicalSpace B := moduleTopology F.Carrier B
  let : MeasurableSpace B := borel B
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  have : IsModuleTopology F.Carrier B := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F.Carrier B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F.Carrier B
  have : BorelSpace B := ⟨rfl⟩
  let : MeasurableSpace Bˣ := borel Bˣ
  have : BorelSpace Bˣ := ⟨rfl⟩
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  have : IsArtinianRing B := IsArtinianRing.of_finite F.Carrier B
  let ν : AdditiveHaarMeasure B := ⟨Measure.addHaar, inferInstance, inferInstance⟩
  let μ := ν.measure
  have : μ.IsAddHaarMeasure := ν.isAddHaar
  let Fhat := simpleFourierSBOfDegree ψ (degree_pos hn) ν
  have hFhat (Φ : SchwartzBruhat B) : (Fhat Φ : B → ℂ) = simpleFourier ψ n μ Φ :=
    funext (simpleFourierSBOfDegree_apply ψ (degree_pos hn) ν Φ)
  obtain ⟨a, hvalues⟩ := exists_cuspidal_simpleZetaValues T hn μ ρ ha hi hc
  obtain ⟨Φ₀, f₀, hf₀, htest₀, htest'₀⟩ := exists_reference_test T hn μ ρ ha.1 hi
  have hscalar (s : ℂ) (hs : a < (s + simpleZetaShift n).re)
      (hs' : -a < (1 - s + simpleZetaShift n).re) :
      ∃ c : ℂ, c ≠ 0 ∧ ∀ (Φ : SchwartzBruhat B) (f : B → ℂ), f ∈ simpleCoefficients ρ →
        simpleZetaIntegral T.normalizedAbs n μ (Fhat Φ) (fun x => f (Ring.inverse x))
          (1 - s + simpleZetaShift n) =
        c * simpleZetaIntegral T.normalizedAbs n μ Φ f (s + simpleZetaShift n) := by
    let z := s + simpleZetaShift n
    have hz : (n : ℂ) - z = 1 - s + simpleZetaShift n := simpleZetaShift_reflection n s
    have hconv (f : B → ℂ) (hf : f ∈ simpleCoefficients ρ) :
        UnitMellinConverges T (simpleUnitHaar T μ) n (fun g => f (g : B)) z ∧
        UnitMellinConverges T (simpleUnitHaar T μ) n (fun g : Bˣ => f (g⁻¹ : Bˣ).val) (n - z) := by
      constructor
      · intro Φ
        obtain ⟨R, _, hR, _⟩ := hvalues Φ Φ f hf
        exact (integrable_simpleZetaIntegrand_iff T hn μ Φ f hf.2 z).mp (hR s hs).1
      · intro Φ
        obtain ⟨_, R', _, hR'⟩ := hvalues Φ Φ f hf
        rw [hz]
        simpa only [Ring.inverse_unit] using
          (integrable_simpleZetaIntegrand_iff T hn μ Φ _ (inverse_coefficient_nonunit ρ hf)
            (1 - s + simpleZetaShift n)).mp (hR' (1 - s) hs').1
    obtain ⟨P, Q, hPQ⟩ := exists_zetaActionPair T hn ν ρ ha hi hc z hconv ψ
    have hPQ' : HasZetaActionPair T n μ ρ z (fun Φ => (Fhat Φ : B → ℂ)) P Q := by
      simpa only [hFhat] using hPQ
    obtain ⟨c, hc⟩ := exists_zetaAction_scalar T hn μ ρ ha hi z _ P Q hPQ'
    have he := zeta_scalar_on_coefficients T hn μ ρ z hconv Fhat P Q hPQ' c hc
    change ∀ Φ f, _ at he
    rw [hz] at he
    refine ⟨c, ?_, he⟩
    obtain ⟨Ψ, hΨ⟩ := simpleFourierSBOfDegree_surjective ψ (degree_pos hn) ν Φ₀
    have h := he Ψ f₀ hf₀
    change Fhat Ψ = Φ₀ at hΨ
    rw [hΨ, htest'₀] at h
    intro hz₀
    rw [hz₀, zero_mul] at h
    exact one_ne_zero h
  let q := T.residueCardinality
  have hq : 1 < q := T.residueCardinality_gt_one
  have hq₀ : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  let δ : ℂˣ := (Units.mk0 (q : ℂ) hq₀)⁻¹
  have href (s : ℂ) : (δ : ℂ) / spectralPoint q s = spectralPoint q (1 - s) :=
    (spectralPoint_one_sub hq s).symm
  obtain ⟨_, R₀', _, hR₀'⟩ := hvalues Φ₀ (Fhat Φ₀) f₀ hf₀
  let G := RationalReflection.subst δ R₀'
  let l := a - (simpleZetaShift n).re
  let r := a + (n : ℝ) - (simpleZetaShift n).re
  have hlr : l < r := by
    have hn' : 0 < (n : ℝ) := by exact_mod_cast degree_pos hn
    dsimp only [l, r]
    linarith
  have hbounds (s : ℂ) (hl : l < s.re) (hr : s.re < r) :
      a < (s + simpleZetaShift n).re ∧ -a < (1 - s + simpleZetaShift n).re := by
    dsimp only [l, r] at hl hr
    have hnshift : 1 + 2 * (simpleZetaShift n).re = (n : ℝ) := by
      have h := congrArg Complex.re (simpleZetaShift_reflection n 0)
      simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re,
        Complex.one_re, sub_zero, zero_add] at h
      linarith
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re]
    constructor <;> linarith
  have hG (s : ℂ) (hl : l < s.re) (hr : s.re < r) :
      RationalEvaluation.RegularAt G (spectralPoint q s) ∧
      ∃ c : ℂ, c ≠ 0 ∧ RatFunc.eval (RingHom.id ℂ) (spectralPoint q s) G = c ∧
        ∀ (Φ : SchwartzBruhat B) (f : B → ℂ), f ∈ simpleCoefficients ρ →
          simpleZetaIntegral T.normalizedAbs n μ (Fhat Φ) (fun x => f (Ring.inverse x))
            (1 - s + simpleZetaShift n) =
          c * simpleZetaIntegral T.normalizedAbs n μ Φ f (s + simpleZetaShift n) := by
    obtain ⟨hs, hs'⟩ := hbounds s hl hr
    obtain ⟨c, hc, he⟩ := hscalar s hs hs'
    have hreg : RationalEvaluation.RegularAt R₀' ((δ : ℂ) / spectralPoint q s) :=
      (href s).symm ▸ (hR₀' (1 - s) hs').2.1
    refine ⟨RationalEvaluation.regular_subst δ (spectralPoint_ne_zero hq s) hreg, c, hc, ?_, he⟩
    dsimp only [G]
    rw [RationalEvaluation.eval_subst δ (spectralPoint_ne_zero hq s) hreg, href,
      ← (hR₀' (1 - s) hs').2.2, he Φ₀ f₀ hf₀, htest₀, mul_one]
  have hG₀ : G ≠ 0 := by
    obtain ⟨t, hlt, htr⟩ := exists_between hlr
    obtain ⟨_, c, hc, he, _⟩ := hG (t : ℂ) (by rwa [Complex.ofReal_re]) (by rwa [Complex.ofReal_re])
    intro h
    rw [h, RatFunc.eval_zero] at he
    exact hc he.symm
  refine ⟨G, hG₀, μ, ν.isAddHaar, fun Φ f hf => ?_⟩
  obtain ⟨R, R', hR, hR'⟩ := hvalues Φ (Fhat Φ) f hf
  refine ⟨R, R', hR.hasShifted, ?_, gamma_equation_of_strip hq hlr δ rfl G R R' ?_⟩
  · rw [← hFhat]
    exact hR'.hasShifted
  · intro s hl hr
    obtain ⟨hs, hs'⟩ := hbounds s hl hr
    obtain ⟨hreg, c, _, he, hscalar'⟩ := hG s hl hr
    refine ⟨hreg, (hR s hs).2.1, (hR' (1 - s) hs').2.1, ?_⟩
    rw [he, ← (hR s hs).2.2, ← (hR' (1 - s) hs').2.2]
    exact hscalar' Φ f hf

end Langlands.GodementJacquet.SimpleAlgebra
