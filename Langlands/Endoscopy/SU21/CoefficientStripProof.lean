import Langlands.Endoscopy.SU21.CoefficientStrip
import Langlands.Endoscopy.SU21.TestEvaluationProof
import Langlands.Endoscopy.SU21.WhittakerProof
import Langlands.Endoscopy.SU21.JacquetProof
import Langlands.Endoscopy.SU21.TestSectionProof
import Langlands.Endoscopy.SU21.GammaInductionProof
import Langlands.Endoscopy.SU21.NormSignProof
import Langlands.Endoscopy.SU21.NormGauss
import Langlands.Endoscopy.TateStripProof
import Langlands.HarmonicAnalysis.GeneralScalarHaarScalingProof

/-! # The nonsplit rank-one coefficient on the open strip -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.GroupScheme.SU3Root
open Langlands.LocalClassField (localNorm)

namespace Langlands.Endoscopy.SU21

universe u v

section General

variable {F : Type u} {E : Type v}
  [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [CharZero E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [FiniteDimensional F E] [IsModuleTopology F E]
  [MeasurableSpace F] [BorelSpace F] [MeasurableSpace E] [BorelSpace E]

omit [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [ValuativeRel E] [IsNonarchimedeanLocalField E] [FiniteDimensional F E]
  [IsModuleTopology F E] [MeasurableSpace F] [BorelSpace F] [BorelSpace E] in
/-- The intertwining integral commutes with right translation by `n(b, c)`. -/
theorem intertwine_rightN (dx : AdditiveHaarMeasure E) (dy : AdditiveHaarMeasure (TraceZero F E))
    (f : group F E → ℂ) (b : E) (c : TraceZero F E) :
    intertwine dx dy (rightN b c f) = rightN b c (intertwine dx dy f) := by
  funext g
  simp only [intertwine, rightN, cell, mul_assoc]

/-- For `Re s > 0` every vector of the induced space satisfies the integrability
conditions of the iterated Whittaker integral. -/
theorem whittakerIntegrable_of_mem (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) {χ : Quasicharacter E}
    {μ : ContinuousMonoidHom (normOne F E) ℂˣ} (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1)
    (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1) {s : ℂ} (hs : 0 < s.re) {f : group F E → ℂ}
    (hf : f ∈ induced s χ μ) : WhittakerIntegrable ψE dx dy f := by
  have := GeneralLocalField.secondCountableTopology E
  have : SecondCountableTopology (TraceZero F E) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have hcl : IsClosed (Parameters.traceZero (fieldInvolution F E) : Set E) := by
    have hc : Continuous (Algebra.trace F E) :=
      IsModuleTopology.continuous_of_linearMap (Algebra.trace F E)
    have e : (Parameters.traceZero (fieldInvolution F E) : Set E) =
        {x | Algebra.trace F E x = 0} :=
      Set.ext fun x => mem_traceZero_iff F E x
    rw [e]
    exact isClosed_eq hc continuous_const
  have : LocallyCompactSpace (TraceZero F E) := hcl.locallyCompactSpace
  obtain ⟨hline, hprod⟩ := jacquet F E dx dy χ μ hχ hμ s
  refine ⟨fun b => hline (by linarith) f hf 1 b, ?_⟩
  have hI : Integrable (fun b => ∫ c, cell f 1 b c ∂dy.measure) dx.measure :=
    ((hprod hs).1 f hf 1).integral_prod_left
  simp_rw [integral_mul_const]
  refine hI.norm.mono' (hI.aestronglyMeasurable.mul
    (ψE.continuous_complex.comp continuous_neg).aestronglyMeasurable) (ae_of_all _ fun b => ?_)
  simp only [norm_mul, UnitaryAdditiveCharacter.norm_complex, mul_one, le_refl]

/-- By uniqueness of Whittaker functionals, the regularized Whittaker functional of the
intertwined vector is a fixed multiple of the Whittaker integral of the vector. -/
theorem exists_intertwine_scalar (ψE : UnitaryAdditiveCharacter E) (dx : AdditiveHaarMeasure E)
    (dy : AdditiveHaarMeasure (TraceZero F E)) (χ : Quasicharacter E)
    (μ : ContinuousMonoidHom (normOne F E) ℂˣ) (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1)
    (hμ : ∀ a, ‖(μ a : ℂ)‖ = 1) (s : ℂ) (hs : 0 < s.re) :
    ∃ z : ℂ, ∀ f ∈ induced s χ μ,
      (WhittakerIntegrable ψE dx dy (intertwine dx dy f) →
        whittaker ψE dx dy (intertwine dx dy f) = z * whittaker ψE dx dy f) ∧
      ∀ u : E, ψE.complex u ≠ 1 →
        regularWhittaker ψE dx dy u (intertwine dx dy f) = z * whittaker ψE dx dy f := by
  have hχ' : ∀ a, ‖(reflected F χ a : ℂ)‖ = 1 := by
    intro a
    show ‖(((χ (barHom F a))⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]
  obtain ⟨Ω, -, hΩ, hΩu, hΩv⟩ := whittakerStatement F E ψE dx dy χ μ hχ hμ s
  obtain ⟨Ω', -, hΩ', -, hΩ'v⟩ := whittakerStatement F E ψE dx dy (reflected F χ) μ hχ' hμ (-s)
  obtain ⟨-, ⟨J, hJ⟩, -⟩ := (jacquet F E dx dy χ μ hχ hμ s).2 hs
  have hmem : ∀ f (hf : f ∈ induced s χ μ),
      intertwine dx dy f ∈ induced (-s) (reflected F χ) μ := by
    intro f hf
    rw [← hJ ⟨f, hf⟩]
    exact (J ⟨f, hf⟩).2
  have hL : IsWhittakerForm ψE (induced s χ μ) (fun f => Ω' (intertwine dx dy f)) := by
    intro f hf
    refine ⟨fun g hg => ?_, fun z => ?_, fun b c => ?_⟩
    · have h : intertwine dx dy (f + g) = intertwine dx dy f + intertwine dx dy g := by
        have h := congrArg Subtype.val (J.map_add ⟨f, hf⟩ ⟨g, hg⟩)
        rw [Submodule.coe_add, hJ, hJ, hJ] at h
        exact h
      simp only [h]
      exact (hΩ' _ (hmem f hf)).1 _ (hmem g hg)
    · have h : intertwine dx dy (z • f) = z • intertwine dx dy f := by
        have h := congrArg Subtype.val (J.map_smul z ⟨f, hf⟩)
        rw [Submodule.coe_smul, hJ, hJ] at h
        exact h
      simp only [h]
      exact (hΩ' _ (hmem f hf)).2.1 z
    · refine ⟨((hΩ f hf).2.2 b c).1, ?_⟩
      simp only [intertwine_rightN]
      exact ((hΩ' _ (hmem f hf)).2.2 b c).2
  obtain ⟨z, hz⟩ := hΩu _ hL
  refine ⟨z, fun f hf => ⟨fun hint => ?_, fun u hu => ?_⟩⟩
  · rw [← (hΩ'v _ (hmem f hf)).1 hint, hz f hf,
      (hΩv f hf).1 (whittakerIntegrable_of_mem ψE dx dy hχ hμ hs hf)]
  · rw [← ((hΩ'v _ (hmem f hf)).2 u hu).2, hz f hf,
      (hΩv f hf).1 (whittakerIntegrable_of_mem ψE dx dy hχ hμ hs hf)]

end General

section Padic

variable {p : ℕ} [Fact p.Prime]

/-- `CoefficientStripStatement`, given the evaluation on tensor sections. -/
theorem coefficientStrip_of (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier]
    (hTE : TestEvaluationStatement F E TF TE) :
    CoefficientStripStatement F E TF TE := by
  let := TF.topology
  let := TE.topology
  let := TF.valuativeRel
  let := TE.valuativeRel
  let := TF.localField
  let := TE.localField
  let : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  let : CharZero E.Carrier := Algebra.charZero_of_charZero (Padic p) E.Carrier
  let : FiniteDimensional F.Carrier E.Carrier := Module.Finite.right (Padic p) F.Carrier E.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace F.Carrier
  let := LocalFieldTopology.totallyDisconnectedSpace E.Carrier
  let := borel F.Carrier
  let := borel E.Carrier
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : BorelSpace E.Carrier := ⟨rfl⟩
  intro _ ψ dx dy dz hdx hdy hdz χ μ η hχ hμ hη ψE C s hs0 hs1
  -- unitarity of the characters and nonvanishing of the factors
  obtain ⟨hηu, hNS⟩ := (normSign F E TF TE).2 η hη
  have hlam : quadraticLambda TF η ψ dx ≠ 0 := (hNS ψ dx hdx).1
  set ξ := restrictChar F.Carrier χ with hξdef
  set κ := inducingChar χ μ with hκdef
  have hξ : ∀ a, ‖(ξ a : ℂ)‖ = 1 := fun a => hχ _
  have hξη : ∀ a, ‖((ξ * η) a : ℂ)‖ = 1 := fun a => by
    rw [show (ξ * η) a = ξ a * η a from rfl, Units.val_mul, norm_mul, hξ, hηu, one_mul]
  have hκ : ∀ a, ‖(κ a : ℂ)‖ = 1 := by
    intro a
    show ‖((χ a * (μ (ratio F.Carrier a))⁻¹ : ℂˣ) : ℂ)‖ = 1
    rw [Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv, hχ, hμ, inv_one, mul_one]
  have h2re : (2 * s).re = 2 * s.re := by simp [Complex.mul_re]
  have h2s0 : 0 < (2 * s).re := by rw [h2re]; linarith
  have h2s1 : (2 * s).re < 1 := by rw [h2re]; linarith
  obtain ⟨-, -, hγκ, -⟩ := TateRecovery.tateStrip E TE κ ψE dz s hκ hdz hs0 (by linarith)
  obtain ⟨-, -, hγξ, -⟩ := TateRecovery.tateStrip F TF ξ ψ dx (2 * s) hξ hdx h2s0 h2s1
  obtain ⟨-, -, hγξη, -⟩ := TateRecovery.tateStrip F TF (ξ * η) ψ dx (2 * s) hξη hdx h2s0 h2s1
  -- quadratic induction at `2 s`
  obtain ⟨hGI, -⟩ := gammaInduction F E TF TE ψ dx dz η ξ hdx hdz hη hξ
  have hGI2 : quadraticLambda TF η ψ dx *
      TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) ψE dz (2 * s) =
      TateRecovery.tateGamma TF ξ ψ dx (2 * s) *
        TateRecovery.tateGamma TF (ξ * η) ψ dx (2 * s) :=
    hGI (2 * s) h2s0 h2s1
  have hlift : normLift F.Carrier χ = ξ.comp (localNorm TF TE) := by
    refine ContinuousMonoidHom.ext fun a => ?_
    have harg : a * barUnit (fieldInvolution F.Carrier E.Carrier) a =
        Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom (localNorm TF TE a) := by
      apply Units.ext
      change (a : E.Carrier) * conjugation F.Carrier E.Carrier (a : E.Carrier) =
        algebraMap F.Carrier E.Carrier (Algebra.norm F.Carrier (a : E.Carrier))
      rw [NormInduction.algebraMap_norm_eq F.Carrier (a : E.Carrier), NormInduction.quadConj,
        algebraMap_trace]
      ring
    show χ (a * barUnit (fieldInvolution F.Carrier E.Carrier) a) =
      χ (Units.map (algebraMap F.Carrier E.Carrier).toMonoidHom (localNorm TF TE a))
    rw [harg]
  -- the test section
  obtain ⟨⟨φ, h, hsupp, hne⟩, hTS⟩ := testSection F.Carrier E.Carrier ψ dz dy hdz hdy
  obtain ⟨⟨f₀, hf₀, -⟩, hW⟩ := hTS χ μ hχ hμ s φ h
  have hW₀ : whittaker ψE dz dy f₀ ≠ 0 := by
    intro h0
    apply hne
    rw [← hW f₀ hf₀]
    exact h0
  obtain ⟨hJint, hJeval⟩ := hTE ψ dx dy dz hdx hdy hdz χ μ hχ hμ s hs0 hs1 φ h f₀ hsupp hf₀
  obtain ⟨z, hz⟩ := exists_intertwine_scalar ψE dz dy χ μ hχ hμ s hs0
  have hzf₀ := (hz f₀ hf₀.1).1 hJint
  rw [hJeval, hlift] at hzf₀
  have hzval : z = TateRecovery.tateGamma TF ξ ψ dx (2 * s) /
      (TateRecovery.tateGamma TE κ ψE dz s *
        TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) ψE dz (2 * s)) :=
    (mul_right_cancel₀ hW₀ hzf₀).symm
  have hγρ : TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) ψE dz (2 * s) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hGI2
    exact mul_ne_zero hγξ hγξη hGI2.symm
  have hCz : C s * z = 1 := by
    show (quadraticLambda TF η ψ dx)⁻¹ * TateRecovery.tateGamma TE κ ψE dz s *
      TateRecovery.tateGamma TF (ξ * η) ψ dx (2 * s) * z = 1
    rw [hzval]
    calc _ = (TateRecovery.tateGamma TF ξ ψ dx (2 * s) *
            TateRecovery.tateGamma TF (ξ * η) ψ dx (2 * s)) /
          (quadraticLambda TF η ψ dx *
            TateRecovery.tateGamma TE (ξ.comp (localNorm TF TE)) ψE dz (2 * s)) *
          (TateRecovery.tateGamma TE κ ψE dz s / TateRecovery.tateGamma TE κ ψE dz s) := by
          ring
      _ = 1 := by rw [div_self hγκ, mul_one, ← hGI2, div_self (mul_ne_zero hlam hγρ)]
  have hC : C s ≠ 0 := left_ne_zero_of_mul_eq_one hCz
  refine ⟨hC, fun u hu c => ⟨fun hc => ?_, fun hc f hf => ?_⟩⟩
  · have h1 := hc f₀ hf₀.1
    unfold GenericIntertwining.LocalCoefficientAt at h1
    rw [(hz f₀ hf₀.1).2 u hu, ← mul_assoc] at h1
    have hcz : c * z = 1 := by
      have := mul_right_cancel₀ hW₀ (h1.trans (one_mul _).symm)
      exact this
    calc c = c * (z * C s) := by rw [mul_comm z, hCz, mul_one]
      _ = C s := by rw [← mul_assoc, hcz, one_mul]
  · subst hc
    show C s * regularWhittaker ψE dz dy u (intertwine dz dy f) = whittaker ψE dz dy f
    rw [(hz f hf).2 u hu, ← mul_assoc, hCz, one_mul]

/-- The nonsplit rank-one coefficient on the open strip `0 < Re s < 1/2`. -/
theorem coefficientStrip (F : PadicField.{u} p) (E : PadicField.{v} p)
    (TF : F.TopologicalData) (TE : E.TopologicalData)
    [Algebra F.Carrier E.Carrier] [IsScalarTower (Padic p) F.Carrier E.Carrier]
    [Algebra.IsQuadraticExtension F.Carrier E.Carrier] :
    CoefficientStripStatement F E TF TE :=
  coefficientStrip_of F E TF TE (testEvaluation F E TF TE)

end Padic

end Langlands.Endoscopy.SU21
