import Langlands.Covering.KazhdanPatterson.KPLeviCyclicBlockMap
import Langlands.Covering.KazhdanPatterson.KPLeviQuotientData

/-! # Spherical parameters from finite cyclic coefficients on Levi blocks -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global GeneralLinear NumberField IsDedekindDomain KTheory
open Covering.GenuineAutomorphic Filter GlobalClassFieldTheory.Reciprocity Langlands.Unramified
open GeneralLinear.Iwasawa (IsUniformizingElement)
open CompletionPadic PadicField.TopologicalData PowerAdaptedSection Langlands.Analysis
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (B : BlockShape (r+1))
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "Λ" => C.coveredLeviAutomorphicSubgroup B

/-- A genuine discrete Levi summand with one nonzero vector with finite block
coefficients and the prescribed localized induction almost everywhere. -/
def KPTraceCoverData.HasCyclicLeviLine (Q : C.LeviQuotientData B)
    (V : Finset (Global.FinitePlace K)) (u : {v // v ∉ V} → Eigenvalues (r+1)) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
  let E := Q.2.2.val
  let ξ := blockQuotientL2Action E.ν E.hν
  ∃ Z : Submodule ℂ (Lp ℂ 2 E.ν), IsIrreducibleSubrepresentation ξ Z ∧
    (∀ a, ∀ z ∈ Z, ξ (coveredLeviCoefficient P B (inl C.datum.cocycle)
      (kpNumberFieldAdelicProjection_inl C.datum) a) z = (C.ε.val a : ℂ) • z) ∧
    (∀ᶠ v : Global.FinitePlace K in cofinite, ∀ hvV : v ∉ V,
      ∀ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ},
        IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ →
          C.HasLocalizedInduction v hv B ξ Z ϖ (u ⟨v,hvV⟩)) ∧
    ∃ z ∈ Z, z ≠ 0 ∧ C.HasFiniteBlockCoefficients B ξ z

variable {C} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- Recover the proper Levi parameter from one vector with finite block coefficients. -/
theorem KPLeviParameter.of_cyclicLeviLine [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (Q : C.LeviQuotientData (kpLeviShape l hs))
    (h : C.HasCyclicLeviLine (kpLeviShape l hs) Q V u) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u := by
  let := C.topology
  let := C.datum.adelicTopology
  let : ∀ i, MeasurableSpace (coveredBlock P (kpLeviShape l hs) i) := fun _ => borel _
  let : MeasurableSpace (LeftCosetSpace (C.coveredLeviAutomorphicSubgroup (kpLeviShape l hs))) :=
    borel _
  let : ∀ i, MeasurableSpace (LeftCosetSpace (C.coveredBlockAutomorphicSubgroup (kpLeviShape l hs) i)) :=
    fun _ => borel _
  obtain ⟨Z,hZ,hg,hl,z,hz,hn,hf⟩ := h
  have : CompleteSpace Z := hZ.1.completeSpace_coe
  let D := Q.2.1
  let E := Q.2.2.val
  let J : Lp ℂ 2 E.ν →ₗᵢ[ℂ] Lp ℂ 2 (Measure.pi fun i => (D i).ν) :=
    Lp.compMeasurePreservingₗᵢ ℂ _ Q.2.2.property
  have hJ (p) (x : Lp ℂ 2 E.ν) := blockQuotientL2Action_pullback D E Q.2.2.property _ _
    (C.leviQuotientProduct_translate (kpLeviShape l hs) Q.1 p) x
  obtain ⟨S,hm⟩ := C.globalBlockMap_of_finiteCoefficients (kpLeviShape l hs)
    (Nat.succ_pos r) h1 (ξ := blockQuotientL2Action E.ν E.hν)
    (fun g x => Lp.norm_compMeasurePreserving x (E.hν g)) Z hZ.2.2.1 hg z hz hf
    D J.toContinuousLinearMap hJ (fun h => hn (J.injective (h.trans (map_zero J).symm)))
  exact KPLeviParameter.of_adelicInduction h1 hk e he hm hl

end Langlands.KazhdanPatterson
