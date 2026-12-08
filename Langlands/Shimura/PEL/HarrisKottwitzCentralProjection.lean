import Langlands.Shimura.PEL.HarrisKottwitzCentralTranslation
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalIntegrability

/-! # Central projection of Harris stable orbital integrals -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Topology
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "Zs" => (Subgroup.center G ⊓ normOne σ : Subgroup G)
local notation "Z₁" => ↥Zs

local instance centreMeasurable : MeasurableSpace Z₁ := borel Z₁
local instance centreBorel : BorelSpace Z₁ := ⟨rfl⟩

set_option maxHeartbeats 500000 in
private theorem orbitalIntegral_centralAverage {μ : Measure G₁} {γ : G} {c : ℝ}
    (ν : Measure Z₁) [IsFiniteMeasure ν] {wgt : Z₁ → ℂ} (hw : Continuous wgt)
    {χ : Subgroup.center G →* ℂˣ}
    (hγ : IsSemisimple D C γ) (O : OrbitalMeasures D C μ γ c) (f : TestFunction σ χ) :
    Integrable (fun z : Z₁ => wgt z * orbitalIntegral (normalized σ γ) O.quotient
      (orbitalTest D γ (fun a => f.toFun ((z : G) * a)))) ν ∧
    orbitalIntegral (normalized σ γ) O.quotient
      (orbitalTest D γ (fun a : G => ∫ z : Z₁, wgt z * f.toFun ((z : G) * a) ∂ν)) =
    ∫ z : Z₁, wgt z * orbitalIntegral (normalized σ γ) O.quotient
      (orbitalTest D γ (fun a => f.toFun ((z : G) * a))) ∂ν := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : CompactSpace Z₁ := compactSpace_centreNormOne D C
  let : SecondCountableTopology (orbitalQuotient D γ) :=
    (leftQuotient_isOpenQuotientMap (sliceCentralizer D γ)).secondCountableTopology
  let : LocallyCompactSpace (orbitalQuotient D γ) :=
    leftQuotient_locallyCompactSpace (sliceCentralizer D γ)
  let : IsMulRightInvariant O.centralizer := O.rightInvariant
  let : O.quotient.Regular := O.compatible.regular
  let θ := MonoidHom.id G₁
  let δ := normalized σ γ
  let j := twistedOrbitFunction θ δ id
  have hj : IsClosedEmbedding j :=
    isClosedEmbedding_twistedOrbitFunction_id θ continuous_id δ
      (by simpa only [θ, δ, twistedConj_apply, MonoidHom.id_apply] using
        isClosed_normalizedOrbit D C γ hγ)
  let ι := centreNormOneToNormOne D
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let fγ := orbitalTest D γ f.toFun
  have hfγ : Continuous fγ :=
    (continuous_of_isSmoothReal σ f.smooth).comp (continuous_const.mul continuous_subtype_val)
  have hfc : HasCompactSupport fγ := by
    dsimp only [fγ]
    rw [orbitalTest_eq_scale_smul D f γ]
    exact f.compact.mono (Function.support_const_smul_subset _ _)
  let B : Z₁ × G₁ → ℂ := fun p => wgt p.1 * fγ (ι p.1 * p.2)
  have hB : Continuous B := (hw.comp continuous_fst).mul
    (hfγ.comp ((hι.comp continuous_fst).mul continuous_snd))
  have hBc : HasCompactSupport B := by
    let K := (fun p : Z₁ × G₁ => (p.1, (ι p.1)⁻¹ * p.2)) '' (Set.univ ×ˢ tsupport fγ)
    have hK : IsCompact K := (isCompact_univ.prod hfc).image
      (continuous_fst.prodMk ((hι.comp continuous_fst).inv.mul continuous_snd))
    refine HasCompactSupport.intro hK fun p hp => ?_
    have hz : fγ (ι p.1 * p.2) = 0 := by
      by_contra hn
      exact hp ⟨(p.1, ι p.1 * p.2), ⟨Set.mem_univ _, subset_tsupport _ hn⟩, by simp⟩
    simp only [B, hz, mul_zero]
  let j' := Prod.map (id : Z₁ → Z₁) j
  have hj' : IsClosedEmbedding j' := IsClosedEmbedding.id.prodMap hj
  let J (z : Z₁) := twistedOrbitFunction θ δ (orbitalTest D γ (fun a => f.toFun ((z : G) * a)))
  have hJ (z : Z₁) (q : orbitalQuotient D γ) : J z q = fγ (ι z * j q) := by
    refine Quotient.inductionOn q fun x => ?_
    change f.toFun ((z : G) * (scalarPoint σ (scale σ γ) * (x⁻¹ * δ * x).val)) =
      f.toFun (scalarPoint σ (scale σ γ) * ((z : G) * (x⁻¹ * δ * x).val))
    rw [← mul_assoc (z : G), ← mul_assoc (scalarPoint σ (scale σ γ)),
      Subgroup.mem_center_iff.mp z.property.1 (scalarPoint σ (scale σ γ))]
  have hcomposed : Function.uncurry (fun z q => wgt z * J z q) = B ∘ j' := by
    funext p
    change wgt p.1 * J p.1 p.2 = wgt p.1 * fγ (ι p.1 * j p.2)
    rw [hJ]
  have hint : Integrable (Function.uncurry (fun z q => wgt z * J z q)) (ν.prod O.quotient) := by
    rw [hcomposed]
    exact (hB.comp hj'.continuous).integrable_of_hasCompactSupport (hBc.comp_isClosedEmbedding hj')
  have hAvg (q : orbitalQuotient D γ) : twistedOrbitFunction θ δ
      (orbitalTest D γ (fun a : G => ∫ z : Z₁, wgt z * f.toFun ((z : G) * a) ∂ν)) q =
        ∫ z : Z₁, wgt z * J z q ∂ν :=
    Quotient.inductionOn q fun _ => rfl
  have hInner (z : Z₁) : (∫ q, wgt z * J z q ∂O.quotient) =
      wgt z * orbitalIntegral δ O.quotient (orbitalTest D γ (fun a => f.toFun ((z : G) * a))) :=
    integral_const_mul _ _
  refine ⟨hint.integral_prod_left.congr (Filter.Eventually.of_forall hInner), ?_⟩
  change (∫ q, twistedOrbitFunction θ δ
    (orbitalTest D γ (fun a : G => ∫ z : Z₁, wgt z * f.toFun ((z : G) * a) ∂ν)) q
    ∂O.quotient) = _
  simp_rw [hAvg]
  rw [← integral_integral_swap hint]
  exact integral_congr_ae (Filter.Eventually.of_forall hInner)

set_option maxHeartbeats 500000 in
/-- Compact central averaging commutes with the finite signed sum of real orbital integrals. -/
theorem stableOrbitalIntegral_centralAverage {μ : Measure G₁} {γ : G}
    (ν : Measure Z₁) [IsFiniteMeasure ν] {wgt : Z₁ → ℂ} (hw : Continuous wgt)
    {χ : Subgroup.center G →* ℂˣ}
    (N : StableClassMeasures D C μ γ) (f : TestFunction σ χ) :
    stableOrbitalIntegral D C N (fun a : G => ∫ z : Z₁, wgt z * f.toFun ((z : G) * a) ∂ν) =
      ∫ z : Z₁, wgt z * stableOrbitalIntegral D C N (fun a => f.toFun ((z : G) * a)) ∂ν := by
  have h i := orbitalIntegral_centralAverage D C ν hw (N.semisimple i) (N.orbital i) f
  unfold stableOrbitalIntegral
  simp_rw [fun i => (h i).2, ← integral_const_mul]
  rw [← integral_finsetSum Finset.univ (fun i _ => (h i).1.const_mul (centralizerSign D C _))]
  apply integral_congr_ae
  filter_upwards with z
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

set_option maxHeartbeats 500000 in
/-- Equality of stable orbital values before compact central projection implies
equality after projection at trace-density scale one. -/
theorem stableOrbitalIntegral_centralAverage_eq {μ : Measure G₁} [IsHaarMeasure μ] {γ : G}
    (ν : Measure Z₁) [IsFiniteMeasure ν] {wgt : Z₁ → ℂ} (hw : Continuous wgt)
    {χ : Subgroup.center G →* ℂˣ}
    (hγ : IsSemisimple D C γ) (N : StableClassMeasures D C μ γ) (hN : N.densityScale = 1)
    (f₁ f₂ : TestFunction σ χ)
    (h : ∀ a : G, IsSemisimple D C a → ∀ P : StableClassMeasures D C μ a,
      stableOrbitalIntegral D C P f₁.toFun = stableOrbitalIntegral D C P f₂.toFun) :
    stableOrbitalIntegral D C N (fun a : G => ∫ z : Z₁, wgt z * f₁.toFun ((z : G) * a) ∂ν) =
      stableOrbitalIntegral D C N (fun a : G => ∫ z : Z₁, wgt z * f₂.toFun ((z : G) * a) ∂ν) := by
  rw [stableOrbitalIntegral_centralAverage D C ν hw, stableOrbitalIntegral_centralAverage D C ν hw]
  apply integral_congr_ae
  filter_upwards with z
  obtain ⟨P, hP⟩ := exists_stableClassMeasures_central_mul D C N hN z
  rw [← hP f₁.toFun, ← hP f₂.toFun, h _ (isSemisimple_central_mul D C z hγ) P]

include C in
private theorem exists_centrallyCovariant_eq_centralAverage
    (ν : Measure Z₁) [IsHaarMeasure ν]
    {χ : Subgroup.center G →* ℂˣ} (hχ : Continuous χ) (f : TestFunction σ χ) :
    ∃ f' : TestFunction σ χ,
      f'.toFun = centralAverage Zs ν (χ.comp (centreNormOneToCentre D)) f.toFun ∧
      IsCentrallyCovariant D f' := by
  let ψ := χ.comp (centreNormOneToCentre D)
  let avg := centralAverage Zs ν ψ f.toFun
  have hψ : Continuous ψ := hχ.comp (continuous_subtype_val.subtype_mk _)
  have hZ : Continuous fun z : Z₁ => (z : G) := continuous_subtype_val
  let : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  let : CompactSpace Z₁ := compactSpace_centreNormOne D C
  have hsmooth : AlgebraInvolution.IsSmoothReal σ avg :=
    isSmoothReal_centralIntegral inf_le_left hZ ν (Units.continuous_val.comp hψ.inv) f.smooth
  have hcompact : HasCompactSupport fun g : G₁ => avg g :=
    hasCompactSupport_centralAverage_normOne inf_le_right hZ ν ψ f.compact
  have hequiv (r : positiveRealScalars) (g : G) :
      avg (scalarPoint σ r.1 * g) = (χ (scalarCentral σ r.1) : ℂ) * avg g :=
    centralAverage_mul_of_mem_center inf_le_left ν ψ (f.equivariant r) g
  refine ⟨⟨avg, hsmooth, hcompact, hequiv⟩, rfl, fun z g => ?_⟩
  let s := scale σ (z : G)
  have hs : (scalarPoint σ s)⁻¹ * (z : G) ∈ Subgroup.center G :=
    Subgroup.mul_mem _ (Subgroup.inv_mem _ (scalarCentral σ s).2) z.2
  let z₁ : Z₁ :=
    ⟨(normalized σ (z : G) : G), Subgroup.mem_inf.mpr ⟨hs, (normalized σ (z : G)).2⟩⟩
  have hz : (z : G) = scalarPoint σ s * (z₁ : G) := (scalarPoint_mul_normalized σ (z : G)).symm
  have hχz : χ z = χ (scalarCentral σ s) * ψ z₁ := by
    change χ z = χ (scalarCentral σ s) * χ (centreNormOneToCentre D z₁)
    rw [← map_mul]
    exact congrArg χ (Subtype.ext hz)
  change avg ((z : G) * g) = (χ z : ℂ) * avg g
  have hself : avg ((z₁ : G) * g) = (ψ z₁ : ℂ) * avg g :=
    centralAverage_mul_self inf_le_left ν ψ f.toFun z₁ g
  rw [hz, mul_assoc, hequiv ⟨s, scale_mem_positiveRealScalars σ _⟩, hself, hχz,
    Units.val_mul, mul_assoc]

private theorem hasTrace_iff_eq_centralAverage
    (ν : Measure Z₁) [IsProbabilityMeasure ν]
    {χ : Subgroup.center G →* ℂˣ} (f f' : TestFunction σ χ)
    (hf' : f'.toFun = centralAverage Zs ν (χ.comp (centreNormOneToCentre D)) f.toFun)
    (μ : Measure G₁) [IsHaarMeasure μ] (P : RealRepresentation.{u,v,w,h} D C)
    (hP : HasCentralCharacter σ P.linearAction χ⁻¹) (c : ℂ) :
    P.HasTrace μ f'.toFun c ↔ P.HasTrace μ f.toFun c := by
  rw [hasTrace_iff_integratedTestFunction, hasTrace_iff_integratedTestFunction]
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  have heq : P.integratedTestFunction μ f' = P.integratedTestFunction μ f := by
    ext x
    change (∫ g : G₁, f'.toFun g • P.action g x ∂μ) =
      ∫ g : G₁, f.toFun g • P.action g x ∂μ
    rw [hf']
    exact integral_centralAverage_smul_action ν f μ P hP x
  rw [heq]

/-- Compact central averaging makes the tests covariant by the full real centre,
preserves equality of their unit-density stable orbital integrals, and preserves their
traces on representations with the inverse character. -/
theorem exists_centrallyCovariant_pair_eq_stableOrbitalIntegral
    (μ : Measure G₁) [IsHaarMeasure μ]
    {χ : Subgroup.center G →* ℂˣ} (hχ : Continuous χ) (f₁ f₂ : TestFunction σ χ)
    (h : ∀ γ : G, IsSemisimple D C γ → ∀ N : StableClassMeasures D C μ γ,
      stableOrbitalIntegral D C N f₁.toFun = stableOrbitalIntegral D C N f₂.toFun) :
    ∃ f₁' f₂' : TestFunction σ χ, IsCentrallyCovariant D f₁' ∧ IsCentrallyCovariant D f₂' ∧
      (∀ γ : G, IsSemisimple D C γ → ∀ N : StableClassMeasures D C μ γ, N.densityScale = 1 →
        stableOrbitalIntegral D C N f₁'.toFun = stableOrbitalIntegral D C N f₂'.toFun) ∧
      ∀ P : RealRepresentation.{u,v,w,h} D C, HasCentralCharacter σ P.linearAction χ⁻¹ → ∀ c : ℂ,
        (P.HasTrace μ f₁'.toFun c ↔ P.HasTrace μ f₁.toFun c) ∧
        (P.HasTrace μ f₂'.toFun c ↔ P.HasTrace μ f₂.toFun c) := by
  let : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  let : CompactSpace Z₁ := compactSpace_centreNormOne D C
  let ν : Measure Z₁ := haarMeasure ⊤
  let : IsHaarMeasure ν := isHaarMeasure_haarMeasure _
  let : IsProbabilityMeasure ν := by
    refine ⟨?_⟩
    have hν := haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts Z₁))
    rw [TopologicalSpace.PositiveCompacts.coe_top] at hν
    exact hν
  obtain ⟨f₁', hf₁', hc₁⟩ := exists_centrallyCovariant_eq_centralAverage D C ν hχ f₁
  obtain ⟨f₂', hf₂', hc₂⟩ := exists_centrallyCovariant_eq_centralAverage D C ν hχ f₂
  refine ⟨f₁', f₂', hc₁, hc₂, ?_, fun P hP c => ⟨?_, ?_⟩⟩
  · intro γ hγ N hN
    rw [hf₁', hf₂']
    exact stableOrbitalIntegral_centralAverage_eq D C ν
      (Units.continuous_val.comp (hχ.comp (continuous_subtype_val.subtype_mk _)).inv)
      hγ N hN f₁ f₂ h
  · exact hasTrace_iff_eq_centralAverage D C ν f₁ f₁' hf₁' μ P hP c
  · exact hasTrace_iff_eq_centralAverage D C ν f₂ f₂' hf₂' μ P hP c

end Langlands.Shimura.KottwitzReal
