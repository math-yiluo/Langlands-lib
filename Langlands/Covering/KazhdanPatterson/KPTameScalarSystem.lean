import Langlands.Covering.KazhdanPatterson.KPTameParameterLast
import Langlands.Covering.KazhdanPatterson.KPScalarHeckeCharacter
import Langlands.Covering.KazhdanPatterson.KPEventualTameSystem
import Langlands.Covering.KazhdanPatterson.KPFiniteTateFactor
import Langlands.ClassFieldTheory.Global.RelativeWeilUnramifiedTwist
import Langlands.Representation.RankinSelberg.UnramifiedPairTorusCoefficient
import Langlands.Automorphic.RankOneHeckeUnramifiedPresentation

/-! # A Hecke character for the top coefficient of a tame system -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Automorphic Langlands.Unramified Filter
open GeneralLinear.Iwasawa (IsUniformizingElement)
open scoped WithZero NNReal
open private finitePlace_valuation_equiv from Langlands.Covering.KazhdanPatterson.KPFiniteTateFactor

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K]

/-- Transport a uniformizer across the two completion models when evaluating
an unramified finite component. -/
theorem kpFiniteComponent_uniformizer (χ : HeckeCharacter K) (v : Global.FinitePlace K)
    (hχ : χ.IsUnramifiedAt v) (a : (HeightOneSpectrum.adicAbv K v).Completionˣ)
    (ha : IsUniformizingElement (ValuativeRel.valuation _) a) :
    χ.finiteComponent v (Units.map (finitePlaceCompletionRingEquiv v).toMonoidHom a) =
      χ.finiteUniformizerValue v := by
  have he := RankinSelberg.UnramifiedPairTorus.valuation_eq_of_isUniformizingElement _
    (kpFiniteUniformizer_isUniformizingElement v) ha
  have h := (finitePlace_valuation_equiv v).eq_iff.mp he
  let e := finitePlaceCompletionRingEquiv v
  let T := CompletionPadic.topologicalData v
  change T.discreteValuation (e a) = T.discreteValuation (e (kpFiniteUniformizer v)) at h
  have hp : e (kpFiniteUniformizer v) = (LocalFactor.PadicAbelian.uniformizerUnit T : FiniteCompletion K v) :=
    congrArg Units.val (kpFiniteUniformizer_map v)
  rw [hp, LocalFactor.PadicAbelian.uniformizerUnit_coe, T.discreteValuation_uniformizer] at h
  apply χ.finiteComponent_eq_finiteUniformizerValue v hχ
  change Valued.v (e a) = _
  rw [← ClassFieldTheory.Global.RelativeWeilGroup.discreteValuation_padicField v]
  exact h

/-- The family of products of the Satake eigenvalues. This extracts
the top elementary coefficient without choosing an ordering. -/
def kpTopCoefficientSystem {ι : Type} {r : ℕ} (p : ι → Eigenvalues r) : ι → ℂ :=
  fun w => elementaryCoefficient (p w) r

namespace KPTraceCoverData

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) (V : Finset (Global.FinitePlace K))
local notation "W" => {v // v ∉ V}
local notation "Fv" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift

/-- At almost all finite places, the last elementary coefficient is the
uniformizer value of a single Hecke character trivial on positive real ideles. -/
theorem exists_tameSystem_last
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : W, (Fv w)ˣ) (hϖ : ∀ w : W, IsUniformizingElement (ValuativeRel.valuation (Fv w)) (ϖ w)) :
    letI := C.topology
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X : Submodule ℂ (Lp ℂ 2 ν)}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∃ χ : HeckeCharacter K, (∀ t : ℝ≥0ˣ, χ.onIdeles (PositiveRealIdeles.full K t) = 1) ∧
      ∀ᶠ v in cofinite, ∀ h : v ∉ V,
        kpTopCoefficientSystem (C.tameSystem V hv ϖ hν X) ⟨v,h⟩ = (χ.finiteUniformizerValue v : ℂ) := by
  let := C.topology
  intro ν hν hfin X hX
  obtain ⟨χ, hχ, hact⟩ := C.exists_scalarHeckeCharacter hν hX
  obtain ⟨S, hS⟩ := HeckeFunctionalEquation.exists_finset_isUnramifiedAt K χ
  obtain ⟨V₀, hV₀⟩ := C.eventually_outsideFixed hν hX
  obtain ⟨x, hx, hne, hfix⟩ := hV₀ V₀ (Finset.Subset.refl _)
  refine ⟨χ, hχ, ?_⟩
  filter_upwards [S.eventually_cofinite_notMem, V₀.eventually_cofinite_notMem] with v hs hv₀ h
  let w : W := ⟨v,h⟩
  let σ := kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
  let D := C.tameSplit v (hv w)
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  let μ : Measure σ.Extension := Measure.haar
  rw [← kpFiniteComponent_uniformizer χ v (hS v hs) (ϖ w) (hϖ w)]
  refine C.tameParameter_last v (hv w) hν μ (ϖ w) hX ⟨x, hx, hne, ?_⟩ _ (hact v (ϖ w))
  intro g hg
  rw [← C.traceFiniteMap_inclusion v g]
  exact hfix _ (C.outside_mem V₀ ⟨v,hv₀⟩ (hv w) hg)

end KPTraceCoverData
end Langlands.KazhdanPatterson
