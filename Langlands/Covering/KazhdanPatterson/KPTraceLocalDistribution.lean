import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedBlock
import Langlands.Covering.KazhdanPatterson.KPTraceLevelIndicator
import Langlands.Covering.KazhdanPatterson.KPTraceIsotypicProducts

/-! # Distribution characters in finite covering coordinates -/
noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6400000

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField IsDedekindDomain
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.Correspondence Langlands.Unramified Langlands.BaseChange
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical
set_option maxRecDepth 8192

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

open GeneralLinear GeneralLinear.Iwasawa Langlands.Automorphic CompletionPadic
open HarmonicAnalysis HarmonicAnalysis.Distribution
open scoped NNReal

local notation "Q" => KPAutomorphicQuotient C.datum C.rationalLift
local notation "B" => fun i => NormalizedTwoCocycle.Extension (C.datum.localCocycle i)

/-- A local model and test giving one factor of the covering compression. -/
def LocalDistribution (i : KTheory.NumberFieldPlace K) {G : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (e : G ≃* (B) i) :
    letI := C.topology
    ∀ {ν : Measure Q}, IsKPQuotientRightInvariant C.datum C.rationalLift ν →
      Submodule ℂ (Lp ℂ 2 ν) → ((B) i → ℂ) → ℂ → Prop := by
  let := C.topology
  intro ν hν X u a
  exact ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U) (π : Representation ℂ G U)
    (ha : IsAdmissible π) (f : SchwartzBruhat G), π.IsIrreducible ∧
    IsKPL2RightTranslationIsotypic ν hν π ((C.datum.localEmbedding i).comp e.toMonoidHom) X ∧
    (∀ x, u (e x) = f x) ∧ Character.distribution μ π ha f = a

section Selected
variable (v : Global.FinitePlace K)
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "G" => (T).Extension
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

/-- The selected coordinate contributes the prescribed character times the test scale. -/
theorem selectedDistribution [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    [Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion)]
    (μ : Measure G) [μ.IsHaarMeasure] (b : ℝ≥0) (u : SchwartzBruhat G) :
    letI := C.topology
    IsHomeomorph (C.traceLocalEquiv v).symm →
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {X}, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    C.LocalDistribution (.inl v) μ (C.traceLocalEquiv v) hν X (C.kpTraceSelectedFactor v b u)
      ((b : ℂ) * kpIsotypicCharacter μ hν j X u) := by
  let := C.topology
  intro he ν hν hfin X hX
  obtain ⟨U,_,_,π,ha,his,hi⟩ := C.exists_finiteTraceModel v he ν hν hfin X hX
  have hj : (C.datum.localEmbedding (.inl v)).comp (C.traceLocalEquiv v).toMonoidHom = j :=
    MonoidHom.ext fun x => (C.traceLocalEquiv_embedding v x).symm
  refine ⟨U,inferInstance,inferInstance,π,ha,(b : ℂ) • kpTraceProjectedFactor (inl T) (ε).val u,
    hi,by rwa [hj],?_,?_⟩
  · intro x
    change (b : ℂ) * kpTraceProjectedFactor (inl T) (ε).val u
      ((C.traceLocalEquiv v).symm (C.traceLocalEquiv v x)) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  · rw [map_smul,smul_eq_mul,kpTraceProjectedFactor, distribution_antiGenuineProjection μ π ha _ _
      (kpTraceIsotypic C v hX π his hi).2, kpIsotypicCharacter_eq μ ha his hi]

end Selected

variable {V : Finset (Global.FinitePlace K)}

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "E₀" => fun w : W => CompletionPadic.padicField w.val
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "place₀" => fun w : W => (Sum.inl w.val : KTheory.NumberFieldPlace K)
local notation "ι" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
namespace CorrectedPlaces

section Local
variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ) (w : {v // v ∉ V})
local notation "σ" => (σ₀) w
local notation "Fv" => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "j" => (ι) w
local notation "D" => C.tameSplit w.val (hv w)
local notation "Hv" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ w.val
local notation "a₀" => (hδ.2.2 w).1.equiv
local notation "j₀" => hδ.embedding C w
local notation "i₀" => (place₀) w
local notation "G" => (σ).Extension
local notation "χ" => kpFinitePlaceCoefficientCharacter hζ w.val C.ε.val C.ε.property
local notation "U₀" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings i₀)
local notation "P" => projection (C.datum.localCocycle i₀)

open private map_inl from Langlands.Covering.KazhdanPatterson.KPTraceFiniteStar
open private model from Langlands.Covering.KazhdanPatterson.KPTraceCorrectedCharacter
open private unit_volume from Langlands.Covering.KazhdanPatterson.KPTraceUnitScale

private theorem level : kpTraceLevelUnit (D).lift.range (inl σ) (χ).val⁻¹
    (kpTraceTailUnit C.datum C.ε.val i₀ ∘ C.traceLocalEquiv w.val) := by
  refine (C.tail_level i₀ (hv w)).change (C.traceLocalEquiv w.val) (kpFinitePlaceCoefficientEquiv hζ w.val)
    (inl σ) (χ).val _ (C.traceLocalEquiv_level w.val (hv w)) (map_inl C w.val) ?_
  intro a
  simp only [kpFinitePlaceCoefficientCharacter, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

private theorem scale_pos [MeasurableSpace (Subgroup.center ((B) i₀))]
    (p : Measure (Subgroup.center ((B) i₀))) :
    letI := C.topology
    letI := C.group
    ∀ [T2Space ((B) i₀)] [BorelSpace (Subgroup.center ((B) i₀))] [p.IsHaarMeasure],
    0 < kpTraceUnitScale p ((U₀).comap P) := by
  let := C.topology
  let := C.group
  intro _ _ _
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have : T2Space (placeCompletion K i₀) := inferInstanceAs (T2Space Fv)
  have ho : IsOpen (U₀ : Set (GeneralLinear (r+1) (placeCompletion K i₀))) :=
    GeneralLinearGroup.isOpen_integralSubgroup _ _ (isOpen_kpNumberFieldIntegralRings i₀)
  have hc : IsCompact (U₀ : Set (GeneralLinear (r+1) (placeCompletion K i₀))) :=
    GeneralLinearGroup.isCompact_integralSubgroup _ _ (isCompact_kpNumberFieldIntegralRings_inl w.val)
  have hp := C.proj i₀
  have hpr : IsProperMap P := by
    apply Global.isProperMap_groupHom_of_finiteKernel hp.continuous hp.isOpenMap
      (NormalizedTwoCocycle.Extension.projection_surjective _)
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
    exact Set.finite_range _
  refine (unit_volume p ((U₀).comap P) (ho.preimage hp.continuous) (hpr.isCompact_preimage hc) 1
    (fun y => if y ∈ (U₀).comap P then 1 else 0) ?_).1
  intro z
  rw [MonoidHom.one_apply, Units.val_one, mul_one]

/-- A place added to the selected block has a single nonzero distribution value,
uniform in the quotient and in the summand of the corrected spectrum. -/
theorem unitDistribution [MeasurableSpace (Subgroup.center ((B) i₀))]
    (p : Measure (Subgroup.center ((B) i₀))) :
    letI := C.topology
    letI := C.group
    letI := (D).topology
    letI := (D).isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
    letI := (D).t2Space
    letI := (D).locallyCompactSpace
    letI := (D).totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    letI : BorelSpace G := ⟨rfl⟩
    ∀ [T2Space ((B) i₀)] [BorelSpace (Subgroup.center ((B) i₀))] [p.IsHaarMeasure]
      (μ : Measure G) [μ.IsHaarMeasure], ∃ b : ℂ, b ≠ 0 ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A),
    C.LocalDistribution i₀ μ (hδ.coordinate C w) hν X.val (C.correctedCoverUnit w.val p a₀) b := by
  let := C.topology
  let := C.group
  let := (D).topology
  have := (D).isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space Fv (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r+1)
  have := (D).t2Space
  have := (D).locallyCompactSpace
  have := (D).totallyDisconnectedSpace
  have := localSplit_secondCountableTopology σ D
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro _ _ _ μ _
  let := Fintype.ofFinite (rootsOfUnity n Fv)
  let U := kpLiftOpenSubgroup σ D
  have hU := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
  let b : ℂ := kpTraceUnitScale p ((U₀).comap P)
  have hb : b ≠ 0 := by
    unfold b
    exact_mod_cast (scale_pos C w p).ne'
  refine ⟨_,kpTraceLevelIndicator_scale_ne_zero (A := rootsOfUnity n Fv) U hU μ b hb,?_⟩
  intro ν hν hfin A X
  obtain ⟨_,hX,x,hx,hne,hfix⟩ := X.property
  obtain ⟨R,_,_,ρ,_,_,_,ha,hi,his,hg,hline⟩ := model C hδ w ν hν hfin X.val hX
  let π : Representation ℂ G R := ρ.comp (a₀).toMonoidHom
  have hd := hline (IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν μ j₀
    (hδ.continuous_orbit C w ν hν hfin) U hU X.val π his ⟨x,hx,hne,hfix w⟩ ha.1)
  have hj : (C.datum.localEmbedding i₀).comp (hδ.coordinate C w).toMonoidHom = j₀ :=
    MonoidHom.ext fun y => (congrFun (hδ.embedding_eq C w) y).symm
  refine ⟨R,inferInstance,inferInstance,π,ha,b • kpTraceLevelIndicator (inl σ) (χ).val U hU,
    hi,by rwa [hj],?_,?_⟩
  · intro y
    rw [hδ.coordinate_apply C w, ← C.localCoverChange_apply, correctedCoverUnit,
      Function.comp_apply, MulEquiv.symm_apply_apply]
    change b * kpTraceTailUnit C.datum C.ε.val i₀ (C.traceLocalEquiv w.val y) =
      b * kpTraceLevelIndicator (inl σ) (χ).val U hU y
    rw [kpTraceLevelIndicator_eq _ _ _ _ (χ).property (level C w)]
    rfl
  · rw [map_smul,smul_eq_mul]
    exact congrArg (b * ·) (kpTraceLevelIndicator_distribution (inl σ) (χ).val U hU μ π ha hg hd)

end Local
end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData
