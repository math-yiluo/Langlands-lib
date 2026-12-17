import Langlands.Covering.KazhdanPatterson.KPLeviGlobalMap
import Langlands.Covering.KazhdanPatterson.KPSplitSteinbergDatum
import Langlands.Covering.KazhdanPatterson.KPSteinbergExponentUniqueness
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # Adelic cover data for every block rank -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open Global NumberField IsDedekindDomain KTheory Covering.GenuineAutomorphic Filter
open GlobalClassFieldTheory.Reciprocity Langlands.Unramified
open GeneralLinear.Iwasawa (IsUniformizingElement)
open CompletionPadic PadicField.TopologicalData
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r k : ℕ} {c : ℤ}

/-- Given a faithful character of the global roots of unity there are
KP trace cover data with this character in every rank, including rank one. -/
theorem KPTraceCoverData.exists_with_character (hζ : (primitiveRoots n K).Nonempty)
    (r : ℕ) (c : ℤ) (ε : FaithfulCoefficientCharacter (rootsOfUnity n K)) :
    ∃ C : KPTraceCoverData hζ r c, C.ε = ε := by
  let H := WeilHilbertSymbol.kpNumberFieldPlacePairing hζ
  have hH (v : KTheory.NumberFieldPlace K) (a b : (placeCompletion K v)ˣ)
      (hab : (a : placeCompletion K v) + (b : placeCompletion K v) = 1) : H v a b = 1 := by
    change WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b = 1
    rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply, (placeSteinbergSymbol hζ v).swap]
    exact inv_eq_one.mpr ((placeSteinbergSymbol hζ v).steinberg a b hab)
  let : ∀ v : KTheory.NumberFieldPlace K, Infinite (placeCompletion K v) :=
    fun v => Infinite.of_injective _ (algebraMap K (placeCompletion K v)).injective
  let hc := fun v => (exists_kpKernelCharacter_allRanks (H v) (hH v) r).1
  choose ρ hρ using fun v => (exists_kpKernelCharacter_allRanks (H v) (hH v) r).2
  have hcoeff (v : KTheory.NumberFieldPlace K) (α : TypeARoot (r+1)) (a b : (placeCompletion K v)ˣ) :
      ρ v (typeASteinbergDefect α a b) = (H v a b)⁻¹ := hρ v α a b
  let : Infinite (Global.FinitePlace K) := numberField_finitePlaces_infinite K
  let v : Global.FinitePlace K := Classical.ofNonempty
  obtain ⟨Dv,_⟩ := exists_integral_localSplitData (kpFinitePlace_natCast_ne_zero v)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    (kpFinitePlace_rootsOfUnity_pow v)
  obtain ⟨J,hJ,s,hs,τ,hgrp,hOpen,hπ,_⟩ := kpNumberFieldCoverTopology K n hζ r c hc ρ hcoeff v Dv
  exact ⟨⟨hc,ρ,hcoeff,typeATorusQuotientProjection_injective K r,J,hJ,s,hs,τ,hgrp,hOpen,hπ,ε⟩,rfl⟩

/-- Choose trace cover data in another rank with the same global coefficient character. -/
def KPTraceCoverData.inRank (C : KPTraceCoverData hζ r c) (s : ℕ) : KPTraceCoverData hζ s c :=
  (KPTraceCoverData.exists_with_character hζ s c C.ε).choose

@[simp] theorem KPTraceCoverData.inRank_ε (C : KPTraceCoverData hζ r c) (s : ℕ) :
    (C.inRank s).ε = C.ε :=
  (KPTraceCoverData.exists_with_character hζ s c C.ε).choose_spec

variable {R : Type} [NormedAddCommGroup R] [InnerProductSpace ℂ R]
  {C : KPTraceCoverData hζ (r+1) c} {l : Fin k → ℕ} {hs : ∑ i, (l i + 1) = r+1}
  {S : ∀ i, C.CoveredBlockSummand (kpLeviShape l hs) i}
  {ξ : Representation ℂ (coveredLevi (kpNumberFieldAdelicProjection C.datum) (kpLeviShape l hs)) R}
  {Z : Submodule ℂ R} {V : Finset (Global.FinitePlace K)} {u : {v // v ∉ V} → Eigenvalues (r+1)}

/-- A criterion for proper Levi parameters expressed entirely on the
covered Levi and its actual blocks. -/
theorem KPLeviParameter.of_adelicInduction [CompactSpace (AdeleQuotient K)]
    (h1 : KPMezoAssumptionOne n (r+1) c) (hk : 1 < k)
    (e : ∀ w : Global.FinitePlace K, FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (h : C.HasGlobalBlockMap (kpLeviShape l hs) S ξ Z)
    (hl : ∀ᶠ v : Global.FinitePlace K in cofinite, ∀ hvV : v ∉ V,
      ∀ (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
        {ϖ : (HeightOneSpectrum.adicAbv K v).Completionˣ},
        IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K v).Completion) ϖ →
          C.HasLocalizedInduction v hv (kpLeviShape l hs) ξ Z ϖ (u ⟨v,hvV⟩)) :
    KPLeviParameter (V := V) (KPGenuineBlockSystem hζ c) u :=
  KPLeviParameter.of_globalBlockMap h1 hk (fun i => C.inRank (l i + 1))
    (fun _ => C.inRank_ε _) e he h hl

end Langlands.KazhdanPatterson
