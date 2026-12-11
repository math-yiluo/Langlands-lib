import Langlands.Analysis.Local.QuotientProductFactor
import Langlands.BaseChange.KappaOrbitalDescent
import Langlands.BaseChange.NormalizedParabolicConstantTerm

/-! # Continuous compactly supported parabolic constant terms -/

noncomputable section

open MeasureTheory Topology
open scoped CompactlySupported ENNReal NNReal

namespace Langlands.BaseChange

open Langlands.GeneralLinear Langlands.QuotientIntegration

universe u

variable {F : Type u} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F]
  {n : ℕ} (B : BlockShape n) (K : Subgroup (GeneralLinear n F)) [CompactSpace K]

local notation "G" => GeneralLinear n F
local notation "M" => B.Levi F
local notation "U" => B.unipotentRadical F

private def continuousConstantTermKernel (f : C_c(G, ℂ)) : C_c((U × K) × M, ℂ) := by
  let j : M × U → G := fun p => B.leviEmbedding F p.1 * ((p.2 : B.parabolic F) : G)
  have hj : IsClosedEmbedding j := ParabolicConstantTerm.isClosedEmbedding_leviRadical B
  let conj : K × G → G := fun p => (p.1 : G) * p.2 * (p.1 : G)⁻¹
  have hconj : Continuous conj :=
    ((continuous_subtype_val.comp continuous_fst).mul continuous_snd).mul
      (continuous_subtype_val.comp continuous_fst).inv
  let S := j ⁻¹' (conj '' (Set.univ ×ˢ tsupport f))
  have hS : IsCompact S := hj.isCompact_preimage
    ((isCompact_univ.prod f.hasCompactSupport).image hconj)
  let test : (U × K) × M → ℂ := fun p =>
    f ((p.1.2 : G)⁻¹ * j (p.2, p.1.1) * (p.1.2 : G))
  refine ⟨⟨test, ?_⟩, ?_⟩
  · have hk : Continuous fun p : (U × K) × M => (p.1.2 : G) :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
    exact f.continuous.comp ((hk.inv.mul
      (hj.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst)))).mul hk)
  · refine HasCompactSupport.of_support_subset_isCompact
      (((hS.image continuous_snd).prod isCompact_univ).prod (hS.image continuous_fst)) ?_
    intro p hp
    have hpt : (p.2, p.1.1) ∈ S := by
      let g := (p.1.2 : G)⁻¹ * j (p.2, p.1.1) * (p.1.2 : G)
      refine ⟨(p.1.2, g), ⟨Set.mem_univ _, subset_tsupport _ hp⟩, ?_⟩
      change (p.1.2 : G) * g * (p.1.2 : G)⁻¹ = _
      dsimp only [g]
      group
    exact ⟨⟨⟨_, hpt, rfl⟩, Set.mem_univ _⟩, ⟨_, hpt, rfl⟩⟩

variable [MeasurableSpace (B.unipotentRadical F × K)] [BorelSpace (B.unipotentRadical F × K)]
  (μ : Measure (B.unipotentRadical F × K)) [IsFiniteMeasureOnCompacts μ]

/-- Integrating a continuous compact test over the radical and compact
variables gives a continuous compact test on the Levi after multiplication
by any continuous modulus factor. -/
def continuousParabolicConstantTerm (weight : C(M, ℂ)) (f : C_c(G, ℂ)) : C_c(M, ℂ) := by
  let term := compactIntegralFullFactor (U × K) μ (continuousConstantTermKernel B K f)
  exact ⟨⟨fun m => weight m * term m, weight.continuous.mul term.continuous⟩,
    term.hasCompactSupport.mul_left⟩

@[simp] theorem continuousParabolicConstantTerm_apply
    (weight : C(M, ℂ)) (f : C_c(G, ℂ)) (m : M) :
    continuousParabolicConstantTerm B K μ weight f m =
      weight m * ∫ p : U × K, f ((p.2 : G)⁻¹ * (B.leviEmbedding F m *
        ((p.1 : B.parabolic F) : G)) * (p.2 : G)) ∂μ := rfl

/-- The displacement on the upper radical determined by a Levi element. -/
def parabolicRadicalDisplacement (m : M) (u : U) : U :=
  ⟨(B.leviInParabolic F m)⁻¹ * (u : B.parabolic F)⁻¹ * B.leviInParabolic F m * u, by
    change B.leviProjection F
      ((B.leviInParabolic F m)⁻¹ * (u : B.parabolic F)⁻¹ * B.leviInParabolic F m * u) = 1
    have hu : B.leviProjection F u.val = 1 := u.property
    simp only [map_mul, map_inv, hu, BlockShape.leviProjection_section, inv_one, mul_one,
      inv_mul_cancel]⟩

omit [T2Space F] in
theorem continuous_parabolicRadicalDisplacement (m : M) :
    Continuous (parabolicRadicalDisplacement B m) :=
  (((continuous_const.mul continuous_subtype_val.inv).mul continuous_const).mul
    continuous_subtype_val).subtype_mk _

open Langlands.JacquetLanglands Langlands.TraceFormula Langlands.HarmonicAnalysis

local notation "A[" d "]" => twistedCentralizer (MonoidHom.id M) d
local notation "H[" d "]" => glCentralizer (B.leviEmbedding F d)

/-- Multiplication of a centralizer quotient of the Levi, a radical point
and a compact point, valued in the ambient centralizer quotient. -/
def parabolicOrbitalQuotientMap (d : M)
    (hC : H[d] ≤ B.leviSubgroup F) :
    LeftQuotient A[d] × (U × K) → LeftQuotient H[d] :=
  quotientProductMap A[d] H[d] (B.leviEmbeddingContinuous F)
    (fun p => ((p.1 : B.parabolic F) : G) * (p.2 : G))
    (fun a => (leviCentralizerEquiv B d hC a).property)

omit [T2Space F] [CompactSpace K] [MeasurableSpace (U × K)] [BorelSpace (U × K)] in
theorem continuous_parabolicOrbitalQuotientMap (d : M)
    (hC : H[d] ≤ B.leviSubgroup F) :
    Continuous (parabolicOrbitalQuotientMap B K d hC) :=
  continuous_quotientProductMap _ _ _ _
    (((continuous_subtype_val.comp continuous_subtype_val).comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _

private def complexModulus (weight : C(M, ℝ≥0)) : C(M, ℂ) :=
  ⟨fun x => ((weight x : ℝ) : ℂ),
    Complex.continuous_ofReal.comp (NNReal.continuous_coe.comp weight.continuous)⟩

variable [LocallyCompactSpace (GeneralLinear n F)] [SigmaCompactSpace (GeneralLinear n F)]
  [SecondCountableTopology (B.unipotentRadical F × K)]

/-- Quotient product measures and the displacement pushforward give ordinary
orbital descent for continuous compact tests. The scalar from the ambient
Haar product is independent of the test. -/
def ContinuousParabolicOrbitalDescentStatement : Prop :=
  have := ‹SecondCountableTopology (B.unipotentRadical F × K)›;
  have := ‹SigmaCompactSpace (GeneralLinear n F)›;
  have := ‹LocallyCompactSpace (GeneralLinear n F)›;
  ∀ (d : M), IsRegularSemisimple (B.leviEmbedding F d) →
    ∀ (hC : H[d] ≤ B.leviSubgroup F)
    [MeasurableSpace (LeftQuotient A[d])] [BorelSpace (LeftQuotient A[d])]
    [MeasurableSpace (LeftQuotient H[d])] [BorelSpace (LeftQuotient H[d])]
    (νM : Measure (LeftQuotient A[d])) [SFinite νM] [SFinite μ]
    (νG : Measure (LeftQuotient H[d])) [IsFiniteMeasureOnCompacts νG]
    (c : ℝ≥0), 0 < c →
    νG = (c : ℝ≥0∞) • (νM.prod μ).map (parabolicOrbitalQuotientMap B K d hC) →
    ∀ (weight : C(M, ℝ≥0)) (scale : ℝ≥0),
    (∀ a : M, let m := a⁻¹ * d * a
      μ.map (Prod.map (parabolicRadicalDisplacement B m) id) =
        ((scale * weight m : ℝ≥0) : ℝ≥0∞) • μ) →
    ∀ (f : C_c(G, ℂ)),
    twistedOrbitalIntegral (MonoidHom.id G) (B.leviEmbedding F d) νG f =
      (c : ℝ) * (scale : ℝ) *
        twistedOrbitalIntegral (MonoidHom.id M) d νM
          (continuousParabolicConstantTerm B K μ (complexModulus B weight) f)

set_option maxHeartbeats 1500000 in
theorem orbitalIntegral_eq_continuousParabolicConstantTerm :
    ContinuousParabolicOrbitalDescentStatement B K μ := by
  intro d hd hC _ _ _ _ νM _ _ νG _ c hc hν weight scale hpush f
  let g := B.leviEmbedding F d
  let qmap := parabolicOrbitalQuotientMap B K d hC
  have hqc := continuous_parabolicOrbitalQuotientMap B K d hC
  have hclosed : IsClosed (Set.range fun x : G => twistedConj (MonoidHom.id G) x g) := by
    rw [range_conj_eq_orbit]
    exact isClosed_regularSemisimpleOrbit g hd
  let p := twistedOrbitFunction (MonoidHom.id G) g id
  have hp := isClosedEmbedding_twistedOrbitFunction_id (MonoidHom.id G) continuous_id g hclosed
  let ψ := f ∘ p
  have hψc : Continuous ψ := f.continuous.comp hp.continuous
  have hψcs : HasCompactSupport ψ := f.hasCompactSupport.comp_isClosedEmbedding hp
  have hψi : Integrable ψ νG := hψc.integrable_of_hasCompactSupport hψcs
  rw [hν] at hψi
  have hψm := (integrable_smul_measure
    (show (c : ℝ≥0∞) ≠ 0 by exact_mod_cast hc.ne') ENNReal.coe_ne_top).mp hψi
  have hf : Integrable (ψ ∘ qmap) (νM.prod μ) := hψm.comp_measurable hqc.measurable
  let term := continuousParabolicConstantTerm B K μ (complexModulus B weight) f
  have hslice (q : LeftQuotient A[d]) :
      (∫ x, ψ (qmap (q, x)) ∂μ) =
        (scale : ℝ) * twistedOrbitFunction (MonoidHom.id M) d term q := by
    induction q using Quotient.inductionOn with
    | h a =>
      let m := a⁻¹ * d * a
      let h : U × K → ℂ := fun x =>
        f ((x.2 : G)⁻¹ * (B.leviEmbedding F m * ((x.1 : B.parabolic F) : G)) * (x.2 : G))
      let D := Prod.map (parabolicRadicalDisplacement B m) (id : K → K)
      have hD : Continuous D := (continuous_parabolicRadicalDisplacement B m).prodMap continuous_id
      have hh : Continuous h := by
        let hu : U → G := fun u => ((u : B.parabolic F) : G)
        have huc : Continuous hu := continuous_subtype_val.comp continuous_subtype_val
        have hkc : Continuous (fun x : U × K => (x.2 : G)) :=
          continuous_subtype_val.comp continuous_snd
        exact f.continuous.comp ((hkc.inv.mul (continuous_const.mul
          (huc.comp continuous_fst))).mul hkc)
      have hpoint (x : U × K) : ψ (qmap (leftQuotientMap A[d] a, x)) = h (D x) := by
        change f ((B.leviEmbedding F a * (((x.1 : B.parabolic F) : G) * (x.2 : G)))⁻¹ *
          g * (B.leviEmbedding F a * (((x.1 : B.parabolic F) : G) * (x.2 : G)))) = _
        dsimp only [h, D, Prod.map, id, parabolicRadicalDisplacement, m, g]
        simp only [Subgroup.coe_mul, Subgroup.coe_inv, BlockShape.leviInParabolic_val,
          map_mul, map_inv]
        congr 1
        group
      change (∫ x, ψ (qmap (leftQuotientMap A[d] a, x)) ∂μ) = (scale : ℝ) * term m
      simp_rw [hpoint]
      rw [← integral_map hD.measurable.aemeasurable hh.aestronglyMeasurable, hpush a,
        integral_smul_measure, ENNReal.coe_toReal, continuousParabolicConstantTerm_apply]
      change (↑(scale * weight m) : ℝ) • (∫ x, h x ∂μ) =
        (scale : ℝ) * ((weight m : ℝ) * (∫ x, h x ∂μ))
      rw [Complex.real_smul, NNReal.coe_mul, Complex.ofReal_mul, mul_assoc]
  have hψeq : twistedOrbitFunction (MonoidHom.id G) g (f : G → ℂ) = ψ := by
    funext q
    induction q using Quotient.inductionOn with
    | h a => rfl
  unfold twistedOrbitalIntegral
  rw [hψeq, hν, integral_smul_measure,
    integral_map hqc.measurable.aemeasurable hψc.aestronglyMeasurable, ENNReal.coe_toReal]
  change (c : ℝ) • (∫ z, (ψ ∘ qmap) z ∂νM.prod μ) = _
  rw [integral_prod _ hf]
  simp only [Function.comp_apply, hslice]
  rw [integral_const_mul, Complex.real_smul, mul_assoc]

end Langlands.BaseChange
