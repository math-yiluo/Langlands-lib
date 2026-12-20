import Langlands.Covering.KazhdanPatterson.KPLeviCyclicParameter
import Langlands.Covering.KazhdanPatterson.KPLeviCompactCoefficients

/-! # Compact operators on automorphic Levi summands -/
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

namespace KPTraceCoverData

/-- Genuine irreducible summands of the Levi quotient representation. -/
def LeviSummand (Q : C.LeviQuotientData B) : Type :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
  let E := Q.2.2.val
  let ξ := blockQuotientL2Action E.ν E.hν
  {Z : Submodule ℂ (Lp ℂ 2 E.ν) // IsIrreducibleSubrepresentation ξ Z ∧
    ∀ a, ∀ z ∈ Z, ξ (coveredLeviCoefficient P B (inl C.datum.cocycle)
      (kpNumberFieldAdelicProjection_inl C.datum) a) z = (C.ε.val a : ℂ) • z}

namespace LeviSummand
variable {C B} {Q : C.LeviQuotientData B} (S : C.LeviSummand B Q)

/-- Restriction of the quotient representation to the summand. -/
def action : Representation ℂ (coveredLevi P B) S.val :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
  let E := Q.2.2.val
  let ξ := blockQuotientL2Action E.ν E.hν
  let R : Subrepresentation ξ := ⟨S.val,fun g _ h => S.property.1.2.2.1 g _ h⟩
  R.toRepresentation

theorem norm_action (g) (x : S.val) : ‖S.action g x‖ = ‖x‖ :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
  Lp.norm_compMeasurePreserving x.val (Q.2.2.val.hν g)

theorem completeSpace : CompleteSpace S.val := S.property.1.1.completeSpace_coe

theorem nontrivial : Nontrivial S.val := Submodule.nontrivial_iff_ne_bot.mpr S.property.1.2.1

/-- The localized inductions of the summand realize the indicated parameters
at almost all tame places. -/
def Induces (V : Finset (Global.FinitePlace K)) (u : {v // v ∉ V} → Eigenvalues (r+1)) : Prop :=
  letI := C.topology
  letI := C.datum.adelicTopology
  letI : MeasurableSpace (LeftCosetSpace Λ) := borel _
  let E := Q.2.2.val
  let ξ := blockQuotientL2Action E.ν E.hν
  ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ hvV : v ∉ V,
    ∀ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
      {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ},
      IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ →
        C.HasLocalizedInduction v hv B ξ S.val ϖ (u ⟨v,hvV⟩)

variable {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}

theorem cyclicLeviLine (hl : S.Induces V u)
    (ht : HasCompactBlockTest (fun i => S.action.comp (C.powerBlockInclusion B i))) :
    C.HasCyclicLeviLine B Q V u := by
  let := C.topology
  let := C.datum.adelicTopology
  let : MeasurableSpace (LeftCosetSpace Λ) := borel _
  have := S.completeSpace
  obtain ⟨v,hv,hf⟩ := ht.exists_finiteCoefficients (fun i g x => S.norm_action _ x)
  refine ⟨S.val,S.property.1,S.property.2,hl,v.val,v.property,fun h => hv (Subtype.ext h),?_⟩
  intro i
  exact (hf i).map (fun g x => S.norm_action _ x)
    (fun g x => Lp.norm_compMeasurePreserving x (Q.2.2.val.hν (C.powerBlockInclusion B i g)))
    S.val.subtypeL (fun _ _ => rfl)

end LeviSummand
end KPTraceCoverData

variable {C} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- Recover a genuine proper Levi parameter using a factored compact operator
on the summand realizing the local induction data. -/
theorem KPLeviParameter.of_compactLeviTest [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (Q : C.LeviQuotientData (kpLeviShape l hs))
    (S : C.LeviSummand (kpLeviShape l hs) Q) (hl : S.Induces V u)
    (ht : HasCompactBlockTest (fun i => S.action.comp (C.powerBlockInclusion (kpLeviShape l hs) i))) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u :=
  .of_cyclicLeviLine h1 hk e he Q (S.cyclicLeviLine hl ht)

end Langlands.KazhdanPatterson
