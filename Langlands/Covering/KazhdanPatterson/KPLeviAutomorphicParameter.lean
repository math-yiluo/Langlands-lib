import Langlands.Covering.KazhdanPatterson.KPLeviQuotientData

/-! # Spherical parameters from an automorphic Levi summand -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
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
local notation "G" => coveredBlock P B
local notation "Γ" => C.coveredBlockAutomorphicSubgroup B
local notation "j" => fun i => ((G) i).subtype
local notation "Λ" => C.coveredLeviAutomorphicSubgroup B

/-- A genuine discrete Levi summand with a vector having discrete block slices,
whose localized inductions realize the given spherical parameters almost everywhere. -/
def KPTraceCoverData.HasAutomorphicLeviLine (Q : C.LeviQuotientData B)
    (V : Finset (Global.FinitePlace K)) (u : {v // v ∉ V} → Eigenvalues (r+1)) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : ∀ i, MeasurableSpace ((G) i) := fun _ => borel _
  letI : ∀ i, MeasurableSpace (LeftCosetSpace ((Γ) i)) := fun _ => borel _
  letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
  let s := Q.1
  let D := Q.2.1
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
    ∃ z ∈ Z, z ≠ 0 ∧ ∃ φ : LeftCosetSpace Λ → ℂ, ⇑z =ᵐ[E.ν] φ ∧
      HasDiscreteSliceRepresentative (fun i => blockQuotientL2Action (D i).ν (D i).hν)
        (φ ∘ quotientProduct s j Λ)

variable {C} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- Recover the proper Levi parameter from the automorphic quotient model. -/
theorem KPLeviParameter.of_automorphicLeviLine [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (Q : C.LeviQuotientData (kpLeviShape l hs))
    (h : C.HasAutomorphicLeviLine (kpLeviShape l hs) Q V u) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace (C.coveredLeviAutomorphicSubgroup (kpLeviShape l hs))) :=
    borel _
  obtain ⟨Z,hZ,hg,hl,z,hz,hn,φ,hφ,hd⟩ := h
  have : CompleteSpace Z := hZ.1.completeSpace_coe
  have hm := C.hasBlockSliceModel_of_quotient (kpLeviShape l hs) Q.1 Q.2.1 Q.2.2.val
    Q.2.2.property Z hZ.2.2.1 z hz hn φ hφ hd
  exact KPLeviParameter.of_blockSliceModel h1 hk e he hm (blockQuotientL2Action_inner Q.2.2.val) hg hl

end Langlands.KazhdanPatterson
