import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor
import Langlands.HarmonicAnalysis.UnitConjugation.EllipticGermRay
import Langlands.TraceFormula.PiQuotientMeasure

/-! # Quotient normalization for products of elliptic orbits -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula _root_.Topology
open scoped NNReal ENNReal

universe u

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local instance productEllipticSubgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H :=
  Subtype.borelSpace (· ∈ H)

section ProductTorus

variable {ι : Type u} [Fintype ι] {T A : ι → Type u}
  [∀ i, Ring (T i)] [∀ i, Ring (A i)]
  [∀ i, TopologicalSpace (T i)] [∀ i, TopologicalSpace (A i)]
  [∀ i, SecondCountableTopology (T i)ˣ] [∀ i, SecondCountableTopology (A i)ˣ]
  [∀ i, MeasurableSpace (T i)ˣ] [∀ i, BorelSpace (T i)ˣ]
  [∀ i, MeasurableSpace (A i)ˣ] [∀ i, BorelSpace (A i)ˣ]
  [MeasurableSpace (∀ i, T i)ˣ] [BorelSpace (∀ i, T i)ˣ]
  [MeasurableSpace (∀ i, A i)ˣ] [BorelSpace (∀ i, A i)ˣ]

/-- Mapping a Haar product in the units chart agrees with taking the product
of the factor images, then returning from the units chart. -/
theorem map_piUnits_product_measure (j : ∀ i, T i →+* A i)
    (hj : ∀ i, Continuous (Units.map (j i).toMonoidHom))
    (τ : ∀ i, Measure (T i)ˣ) [∀ i, SigmaFinite ((τ i).map (Units.map (j i).toMonoidHom))] :
    let J : (∀ i, T i) →+* ∀ i, A i :=
      RingHom.pi fun i => (j i).comp (Pi.evalRingHom T i)
    ((Measure.pi τ).map ContinuousMulEquiv.piUnits.symm).map (Units.map J.toMonoidHom) =
      (Measure.pi (fun i => (τ i).map (Units.map (j i).toMonoidHom))).map
        ContinuousMulEquiv.piUnits.symm := by
  intro J
  let eT := ContinuousMulEquiv.piUnits (M := T)
  let eA := ContinuousMulEquiv.piUnits (M := A)
  let g (t : ∀ i, (T i)ˣ) : ∀ i, (A i)ˣ := fun i => Units.map (j i).toMonoidHom (t i)
  have hg : Continuous g := continuous_pi fun i => (hj i).comp (continuous_apply i)
  have hJ : (Units.map J.toMonoidHom : (∀ i, T i)ˣ → (∀ i, A i)ˣ) =
      eA.symm ∘ g ∘ eT := rfl
  have heTi : Measurable (eT.symm : (∀ i, (T i)ˣ) → (∀ i, T i)ˣ) :=
    eT.symm.continuous.measurable
  have heAi : Measurable (eA.symm : (∀ i, (A i)ˣ) → (∀ i, A i)ˣ) :=
    eA.symm.continuous.measurable
  have heT : Measurable (eT : (∀ i, T i)ˣ → ∀ i, (T i)ˣ) :=
    eT.continuous.measurable
  change ((Measure.pi τ).map eT.symm).map (Units.map J.toMonoidHom) =
    (Measure.pi (fun i => (τ i).map (Units.map (j i).toMonoidHom))).map eA.symm
  rw [hJ, Measure.map_map (heAi.comp (hg.measurable.comp heT)) heTi,
    show (eA.symm ∘ g ∘ eT) ∘ eT.symm = eA.symm ∘ g by
      funext t
      simp only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply],
    ← Measure.map_map heAi hg.measurable,
    Measure.pi_map_pi (fun i => (hj i).measurable.aemeasurable)]

end ProductTorus

section ProductOrbit

variable {ι : Type u} [Fintype ι] {A : ι → Type u}
  [∀ i, Ring (A i)] [∀ i, TopologicalSpace (A i)] [∀ i, IsTopologicalRing (A i)]
  [∀ i, T2Space (A i)] [∀ i, LocallyCompactSpace (A i)ˣ]
  [∀ i, SecondCountableTopology (A i)ˣ] [∀ i, MeasurableSpace (A i)ˣ]
  [∀ i, BorelSpace (A i)ˣ] [MeasurableSpace (∀ i, A i)ˣ] [BorelSpace (∀ i, A i)ˣ]

/-- A product of closed embedded orbits has compatible measures for the product
ambient Haar and a positive multiple of the product stabilizer Haar.
After multiplication by that scalar, the orbital distribution on a pure tensor
is the product of the factor orbital distributions. -/
theorem exists_compatible_productOrbitalMeasure
    (x : ∀ i, A i) (hx : ∀ i, IsClosedEmbedding (orbitalPoint (x i)))
    (μ : ∀ i, Measure (A i)ˣ) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    (μG : Measure (∀ i, A i)ˣ) (hG : μG.map MulEquiv.piUnits = Measure.pi μ)
    (μC' : ∀ i, Measure (conjugationCentralizer (x i)))
    (hμC'1 : ∀ i, (μC' i).IsHaarMeasure) (hμC'2 : ∀ i, (μC' i).IsMulRightInvariant)
    (ν' : ∀ i, Measure (LeftQuotient (conjugationCentralizer (x i))))
    (hν' : ∀ i, IsCompatible (conjugationCentralizer (x i)) (μ i) (μC' i) (ν' i))
    (hconv' : ∀ i, OrbitalIntegralConverges (x i) (ν' i)) (c : ℝ≥0) (hc : c ≠ 0) :
    let H := conjugationCentralizer x
    ∃ (μH : Measure H) (_ : μH.IsHaarMeasure) (_ : μH.IsMulRightInvariant)
      (ν : Measure (LeftQuotient H)), IsCompatible H μG μH ν ∧
      μH.map Subtype.val =
        c • (Measure.pi (fun i => (μC' i).map Subtype.val)).map ContinuousMulEquiv.piUnits.symm ∧
      ∃ hconv : OrbitalIntegralConverges x ν, ∀ f : ∀ i, SchwartzBruhat (A i),
        c • orbitalDistribution x ν hconv (SchwartzBruhat.piTensor f) =
          ∏ i, orbitalDistribution (x i) (ν' i) (hconv' i) (f i) := by
  classical
  let : ∀ i, IsTopologicalGroup (A i)ˣ := fun i => inferInstance
  let : ∀ i, T2Space (A i)ˣ := fun i => inferInstance
  let H := conjugationCentralizer x
  let C' (i : ι) := conjugationCentralizer (x i)
  let C := Subgroup.pi Set.univ C'
  let e := (ContinuousMulEquiv.piUnits (M := A)).symm
  let : LocallyCompactSpace (∀ i, A i)ˣ := e.symm.toHomeomorph.isOpenEmbedding.locallyCompactSpace
  let : SecondCountableTopology (∀ i, A i)ˣ := e.symm.toHomeomorph.isEmbedding.secondCountableTopology
  have hH : IsClosed (H : Set (∀ i, A i)ˣ) := isClosed_conjugationCentralizer x
  let : LocallyCompactSpace H := hH.locallyCompactSpace
  let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
  have hC (g : ∀ i, (A i)ˣ) : g ∈ C ↔ ∀ i, g i ∈ C' i := by
    simp [C, Subgroup.mem_pi]
  have hC' (i : ι) : IsClosed (C' i : Set (A i)ˣ) := isClosed_conjugationCentralizer (x i)
  have he (g : ∀ i, (A i)ˣ) : e g ∈ H ↔ g ∈ C := by
    rw [hC, mem_conjugationCentralizer_iff]
    simp only [C', mem_conjugationCentralizer_iff]
    exact funext_iff
  let eH := subgroupContinuousMulEquiv e C H he
  let eQ : LeftQuotient C ≃ₜ LeftQuotient H :=
    Homeomorph.Quotient.congr e.toHomeomorph (by
      intro a b
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change b * a⁻¹ ∈ C ↔ e b * (e a)⁻¹ ∈ H
      rw [← map_inv, ← map_mul, he])
  let eP := piLeftQuotientHomeomorph C' C hC
  obtain ⟨μC, hμC1, hμC2, hμC, νC, hνC, hνP⟩ :=
    exists_compatible_piLeftQuotient C' C hC hC' μ μC' hμC'1 hμC'2 ν' hν'
  let μH₀ := μC.map eH
  let ν₀ := νC.map eQ
  let : μC.IsHaarMeasure := hμC1
  let : μC.IsMulRightInvariant := hμC2
  let : μH₀.IsHaarMeasure := eH.isHaarMeasure_map μC
  let : μH₀.IsMulRightInvariant := isMulRightInvariant_map eH μC
  have heMeas : Measurable (e : (∀ i, (A i)ˣ) → (∀ i, A i)ˣ) :=
    e.continuous.measurable
  have heiMeas : Measurable (e.symm : (∀ i, A i)ˣ → ∀ i, (A i)ˣ) :=
    e.symm.continuous.measurable
  have hμG : (Measure.pi μ).map e = μG := by
    rw [← hG]
    change (μG.map e.symm).map e = μG
    rw [Measure.map_map heMeas heiMeas,
      show e ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  let : μG.IsHaarMeasure := hμG ▸ e.isHaarMeasure_map (Measure.pi μ)
  let : μG.IsMulRightInvariant := hμG ▸ isMulRightInvariant_map e (Measure.pi μ)
  have hν₀ : IsCompatible H μG μH₀ ν₀ := by
    rw [← hμG]
    exact isCompatible_map_equiv e C H eH (fun _ => rfl) eQ (fun _ => rfl)
      (Measure.pi μ) μC νC hνC
  have hμH₀ : μH₀.map Subtype.val = (Measure.pi (fun i => (μC' i).map Subtype.val)).map e := by
    rw [← hμC, Measure.map_map heMeas measurable_subtype_coe]
    exact Measure.map_map measurable_subtype_coe eH.continuous.measurable
  let μH := c • μH₀
  let : μH.IsHaarMeasure := IsHaarMeasure.smul μH₀ (ENNReal.coe_ne_zero.mpr hc) ENNReal.coe_ne_top
  let : μH.IsMulRightInvariant := inferInstance
  obtain ⟨ν, hν⟩ := compatibleMeasureExists H hH μG μH
  have hscale : c • ν = ν₀ := by
    simpa only [one_smul] using IsCompatible.smul_eq_smul hH hν₀ hν
      (a := 1) (b := c) (one_smul ℝ≥0 μG).symm rfl
  let : ν.Regular := hν.regular
  let ϕ := eQ.symm.trans eP
  have hϕ (g : (∀ i, A i)ˣ) :
      ϕ (Quotient.mk _ g) = fun i => (Quotient.mk _ (e.symm g i) : LeftQuotient (C' i)) := rfl
  have horbit : orbitalPoint x = Pi.map (fun i => orbitalPoint (x i)) ∘ ϕ := by
    funext q
    induction q using Quotient.inductionOn with
    | h g => rw [Function.comp_apply, hϕ]; rfl
  have hclosed : IsClosedEmbedding (orbitalPoint x) := by
    rw [horbit]
    exact (IsClosedEmbedding.piMap hx).comp ϕ.isClosedEmbedding
  have hconv : OrbitalIntegralConverges x ν := by
    intro f
    have hf : orbitalIntegrand x f = (f : (∀ i, A i) → ℂ) ∘ orbitalPoint x := by
      funext q
      induction q using Quotient.inductionOn with
      | h g => rfl
    rw [hf]
    exact (f.continuous.comp hclosed.continuous).integrable_of_hasCompactSupport
      (f.hasCompactSupport.comp_isClosedEmbedding hclosed)
  refine ⟨μH, inferInstance, inferInstance, ν, hν, ?_, hconv, ?_⟩
  · rw [show μH = c • μH₀ from rfl,
      Measure.map_smul _ measurable_subtype_coe.aemeasurable, hμH₀]
  · intro f
    simp only [orbitalDistribution_apply, ← integral_smul_nnreal_measure, hscale]
    rw [show ν₀ = νC.map eQ.toMeasurableEquiv from rfl, integral_map_equiv]
    let F (q : ∀ i, LeftQuotient (C' i)) := ∏ i, orbitalIntegrand (x i) (f i) (q i)
    have hF (q : LeftQuotient C) :
        orbitalIntegrand x (SchwartzBruhat.piTensor f) (eQ q) = F (eP q) := by
      induction q using Quotient.inductionOn with
      | h g =>
        change (SchwartzBruhat.piTensor f) ((e g)⁻¹.val * x * (e g).val) =
          ∏ i, orbitalIntegrand (x i) (f i) (Quotient.mk _ (g i))
        rw [SchwartzBruhat.piTensor_apply]
        rfl
    let : ∀ i, LocallyCompactSpace (C' i) := fun i => (hC' i).locallyCompactSpace
    let : ∀ i, LocallyCompactSpace (LeftQuotient (C' i)) :=
      fun i => leftQuotient_locallyCompactSpace (C' i)
    let : ∀ i, SecondCountableTopology (LeftQuotient (C' i)) :=
      fun i => (leftQuotient_isOpenQuotientMap (C' i)).secondCountableTopology
    let : ∀ i, (ν' i).Regular := fun i => (hν' i).regular
    let : ∀ i, SigmaFinite (ν' i) := fun i => inferInstance
    change (∫ q, orbitalIntegrand x (SchwartzBruhat.piTensor f) (eQ q) ∂νC) = _
    simp_rw [hF]
    calc
      _ = ∫ q, F q ∂Measure.pi ν' := hνP.integral_comp eP.toMeasurableEquiv.measurableEmbedding F
      _ = _ := integral_fintype_prod_eq_prod (fun i => orbitalIntegrand (x i) (f i))

end ProductOrbit

end Langlands.HarmonicAnalysis.UnitConjugation
