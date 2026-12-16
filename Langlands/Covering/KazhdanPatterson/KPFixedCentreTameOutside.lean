import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevel
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameCompatibility
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameWitness
import Langlands.Covering.KazhdanPatterson.KPStandardCosetGeneration
import Langlands.Covering.KazhdanPatterson.KPLinearParameters
import Langlands.Covering.KazhdanPatterson.KPIrreducibleMeticLocalComponentLiftStatement
import Langlands.Automorphic.Unramified.CuspidalSpectralAttachmentExistenceProof

/-! # Spherical targets for all sufficiently large exceptional sets -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open Filter _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open Langlands.BaseChange Langlands.TraceFormula GeneralLinear.Iwasawa
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)

/-- The given linear class is supported outside `V` and each of its outside
parameters has a spherical fixed-centre target at a generating uniformizer. -/
def HasTameTargetsOutside (V : Finset (Global.FinitePlace K)) : Prop :=
  KPLinearSupport r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) ∧
  ∀ w : {v // v ∉ V}, ∃ hv : (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n, ∃ ϖ : (HeightOneSpectrum.adicAbv K w.val).Completionˣ,
      IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) ϖ ∧
      HasKPStandardGenerators (HeightOneSpectrum.adicAbv K w.val).Completion r ϖ ∧
      letI := (C.tameSplit w.val hv).topology
      letI : MeasurableSpace (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension := borel _
      ∀ (μ : Measure (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension) [μ.IsHaarMeasure],
        ∃ (U W : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (_ : AddCommGroup W) (_ : Module ℂ W)
          (τ : Representation ℂ (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension U)
          (π : Representation ℂ (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K w.val).Completion) W)
          (ha : IsAdmissible τ)
          (hd : Module.finrank ℂ (fixedVectors τ (C.tameSplit w.val hv).lift.range) = 1),
          C.IsFixedCentreTarget w.val e S (C.tameSplit w.val hv) Ω τ π ∧
          C.tameModelParameter w.val hv μ ϖ τ ha hd =
            kpLinearParameters r V (PositiveRankCuspidalClass.ofFixedRank S.isoClass) w

private theorem eventually_outside {α : Type} {P : α → Prop} (hP : ∀ᶠ v in cofinite, P v) :
    ∀ᶠ V : Finset α in atTop, ∀ v ∉ V, P v := by
  have h := eventually_cofinite.mp hP
  filter_upwards [eventually_ge_atTop h.toFinset] with V hV v hv
  exact not_not.mp (fun hn => hv (hV (h.mem_toFinset.mpr hn)))

variable {ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}

/-- Every sufficiently large finite set of exceptional places permits simultaneous
outside targets with the parameter family used in the linear trace. -/
theorem eventually_tameTargetsOutside
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (hs : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hinf : IsCuspidalRealizationSphericalAtInfinity S)
    (hm : ∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v))
    (hω : S.HasCentralCharacter ω)
    (hΩ : letI := C.topology
          IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val ω Ω) :
    ∀ᶠ V in atTop, C.HasTameTargetsOutside e S Ω V := by
  let := C.topology
  obtain ⟨s, hspec⟩ := Automorphic.Unramified.cuspidalSpectralAttachmentExistence.{0,0} K r S
  have ht := eventually_outside (C.eventually_trivialOnTameCentre Ω hΩ.2.1)
  filter_upwards [eventually_ge_atTop s.exceptional, ht] with V hsV htV
  refine ⟨⟨S, rfl, hs, s, hsV, hspec⟩, ?_⟩
  let i : KPSphericalCuspidalFamily n r e V :=
    ⟨(S, s), hsV, hspec, hs, hinf, fun v => (hm v).toMetic⟩
  intro w
  obtain ⟨hv, hU⟩ := htV w.val w.property
  have htuple : C.HasCompatibleTameTuple w.val hv e S Ω (i.parameters w) :=
    C.compatibleTameTuple i w hv (he w.val).2 (heK w.val) hω hΩ hU
  let F := (HeightOneSpectrum.adicAbv K w.val).Completion
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  obtain ⟨ϖ, hϖ, hg⟩ := exists_kpStandardGenerators F r
  refine ⟨hv, ϖ, hϖ, hg, ?_⟩
  let := (C.tameSplit w.val hv).topology
  let : MeasurableSpace (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension := borel _
  intro μ hμ
  rw [kpLinearParameters_apply S hs s hsV hspec]
  exact htuple.target C w.val hv e (he w.val) μ ϖ hϖ

end Langlands.KazhdanPatterson.KPTraceCoverData
