import Langlands.Covering.KazhdanPatterson.KPAuxiliaryTrace
import Langlands.Covering.KazhdanPatterson.KPAdelicComparisonReduction
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceCenterRoots

/-! # Auxiliary components at finite places prime to the covering degree -/

noncomputable section
namespace Langlands.KazhdanPatterson
open GeneralLinear BaseChange IsDedekindDomain NumberField JacquetLanglands MeasureTheory HarmonicAnalysis
open GlobalClassFieldTheory.Reciprocity KTheory LocalField ValuativeRel
open GeneralLinear.Iwasawa (diagonalUnits)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

section
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion

theorem kpFiniteAuxiliary_abs (hv : HeightOneSpectrum.adicAbv K v (n : K) = 1) :
    residueNormalizedAbsoluteValue Fv (n : Fv) = 1 := by
  have hnorm : ‖(n : Fv)‖ = 1 := by
    rw [← map_natCast (algebraMap K Fv) n, norm_algebraMap_finitePlaceCompletion]
    exact hv
  apply residueNormalizedAbsoluteValue_unit Fv (Units.mk0 _ (kpFinitePlace_natCast_ne_zero v (n := n)))
  rw [Valuation.mem_unitGroup_iff]
  change valuation Fv (n : Fv) = 1
  rw [← (valuation Fv).map_one]
  apply le_antisymm <;>
    rw [← Valuation.vle_iff_le (valuation Fv), finitePlaceCompletion_vle_iff v, hnorm, norm_one]
end

set_option maxHeartbeats 1600000 in
/-- A component and matching tests for either auxiliary place. The tests detect
one fixed supercuspidal representation under every normalization of group Haar measure. -/
def KPFiniteAuxiliaryStatement : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {c : ℤ}
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ (r+1) c)
    (v : HeightOneSpectrum (𝓞 K)), 1 < n → HeightOneSpectrum.adicAbv K v (n : K) = 1 →
    let F := (HeightOneSpectrum.adicAbv K v).Completion
    let σ := kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
    letI : MeasurableSpace Fˣ := borel _
    letI : MeasurableSpace (GeneralLinear (r+1) F) := borel _
    haveI : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
    ∀ (μZ : Measure Fˣ) [μZ.IsHaarMeasure],
    ∃ t : C.Component v, IsSupercuspidal t.π.representation ∧
      IsOpen (t.ω.ker : Set Fˣ) ∧ (∀ z : Fˣ, ‖(t.ω z : ℂ)‖ = 1) ∧
      letI := t.D.topology
      haveI := t.D.isTopologicalGroup
      letI : MeasurableSpace σ.Extension := borel _
      ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∀ P Q : Prop,
      ∃ x : KPComparisonPair (kpFinitePlace_natCast_ne_zero v)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c
        (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property) μZ ν t.ω P Q,
        ∀ (μ : Measure (GeneralLinear (r+1) F)) [μ.IsHaarMeasure],
          Character.distribution μ t.π.representation t.hs.isAdmissible x.f ≠ 0

set_option maxHeartbeats 2000000 in
theorem kpFiniteAuxiliary : KPFiniteAuxiliaryStatement := by
  intro K _ _ n r _ c hζ C v hn hv F σ
  let : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  let : MeasurableSpace Fˣ := borel _
  have : BorelSpace Fˣ := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r+1) F) := borel _
  have : BorelSpace (GeneralLinear (r+1) F) := ⟨rfl⟩
  intro μZ _
  obtain ⟨D⟩ := C.exists_twistedSplitting v
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace σ.Extension := borel _
  have hdiag (a b : Fin (r+1) → Fˣ) : σ (diagonalUnits a, diagonalUnits b) =
      torusPairing (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c a b :=
    (kpFinitePlaceTwistedCocycle_apply hζ v c C.hc C.ρ _ _).trans
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v a b)
  obtain ⟨ν,hν,f,ft,hf,_,_,hmatch⟩ := kpAffineComparisonPair hn (kpFinitePlace_natCast_ne_zero v)
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c (Or.inr rfl) hdiag
    (kpFiniteAuxiliary_abs v hv) D μZ
  obtain ⟨π,ω,hi,hsc,ho,hu,hact,hroot,hs,hd⟩ := kpAuxiliaryTrace f hf
  refine ⟨⟨D,π,hs,hi,ω,hact,hroot⟩,hsc,ho,hu,ν,hν,?_⟩
  intro P Q
  obtain ⟨x,hx,_⟩ := hmatch (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property) ω ho P Q
  refine ⟨x,?_⟩
  rw [hx]
  exact hd

end Langlands.KazhdanPatterson
