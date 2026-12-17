import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedCharacter
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedSelected

/-! # Uniform finite blocks for corrected covering tensors -/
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

variable {V : Finset (Global.FinitePlace K)}

local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "E₀" => fun w : W => CompletionPadic.padicField w.val
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "place₀" => fun w : W => (Sum.inl w.val : KTheory.NumberFieldPlace K)
local notation "ι" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val c C.hc C.ρ C.hJ C.s C.hs
open Filter
local notation "Y" => KTheory.NumberFieldPlace K
local notation "B" => fun w => NormalizedTwoCocycle.Extension (C.datum.localCocycle w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K)) tame (r+1)

/-- Beyond `T` the inverse central volumes of the covering units are one. -/
def CoverUnitsNormalized [∀ w : Y, MeasurableSpace (Subgroup.center ((B) w))]
    (p : ∀ w : Y, Measure (Subgroup.center ((B) w))) (T : Finset (Global.FinitePlace K)) : Prop :=
  ∀ v ∉ T, C.scaledCoverUnit v (p (.inl v)) = kpTraceTailUnit C.datum C.ε.val (.inl v)

/-- A single enlargement normalizes the units for every family of selected tests. -/
theorem TensorAverages.exists_normalizedBlock
    [∀ w : Y, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : Y, MeasurableSpace (Subgroup.center ((B) w))]
    {m : ∀ w : Y, Measure (Subgroup.center ((L) w))} {p : ∀ w : Y, Measure (Subgroup.center ((B) w))}
    {ξ : ∀ w : Y, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : Y, Subgroup.center ((B) w) →* ℂˣ}
    (h : C.TensorAverages m p ξ η) [∀ w : Y, BorelSpace (Subgroup.center ((L) w))]
    [∀ w, (m w).IsHaarMeasure] (T₀ : Finset (Global.FinitePlace K)) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : Y, BorelSpace (Subgroup.center ((B) w))] [∀ w, (p w).IsHaarMeasure],
      ∃ T, T₀ ⊆ T ∧ C.CoverUnitsNormalized p T := by
  let := C.topology
  let := C.group
  intro _ _
  have ht := Sum.inl_injective.tendsto_cofinite.eventually (h.unramified C)
  let A := (eventually_cofinite.mp ht).toFinset
  refine ⟨T₀ ∪ A, Finset.subset_union_left, fun v hv => ?_⟩
  have hn : v ∉ A := fun h => hv (Finset.mem_union_right _ h)
  have h₁ := of_not_not (fun h => hn ((eventually_cofinite.mp ht).mem_toFinset.mpr h))
  unfold scaledCoverUnit
  rw [h₁.2.2.2, NNReal.coe_one, Complex.ofReal_one, one_smul]

namespace CorrectedPlaces

variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ)

/-- At a place with trivial correction, the original splitting fixes a line
in the local model of each summand of the corrected index. -/
theorem tameLine (w : W) (hw : w.val ∉ T₀) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A),
    C.HasTameLine w.val (hv w) hν X.val := by
  let := C.topology
  let D := C.tameSplit w.val (hv w)
  let := D.topology
  have := D.isTopologicalGroup
  let F := (HeightOneSpectrum.adicAbv K w.val).Completion
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  have := localSplit_secondCountableTopology ((σ₀) w) D
  let : MeasurableSpace ((σ₀) w).Extension := borel _
  have : BorelSpace ((σ₀) w).Extension := ⟨rfl⟩
  intro ν hν hfin A X
  have he : hδ.embedding C w = (ι) w := by
    ext1 g
    change (ι) w (inl ((σ₀) w) (δ w g) * g) = _
    rw [(hδ.2.2 w).2 hw, MonoidHom.one_apply, map_one, one_mul]
  obtain ⟨_,hx,x,hx',hne,hfix⟩ := X.property
  obtain ⟨U,_,_,π,ha,hi,his,hd⟩ := C.exists_tameTraceModel w.val (hv w) ν hν hfin X.val hx
  have hc := hδ.continuous_orbit C w ν hν hfin
  rw [he] at hc
  have hfix' := hfix w
  rw [he] at hfix'
  refine ⟨U,inferInstance,inferInstance,π,ha,hi,his,hd ?_⟩
  exact IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot hν Measure.haar ((ι) w) hc
    (kpLiftOpenSubgroup ((σ₀) w) D) (isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w)))
    X.val π his ⟨x,hx',hne,hfix'⟩ ha.1

variable {T : Finset (Global.FinitePlace K)} (hT : T₀ ⊆ T) {l : ℕ} (v : Fin l ↪ KTheory.NumberFieldPlace K)
  (hsub : ∀ w ∈ T, Sum.inl w ∈ Set.range v)

include hT hsub in
theorem outsideLine :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A),
    ∀ i ∉ Set.range v, i ∉ kpArchimedeanPlaces K → C.OutsideLine i hν X.val := by
  let := C.topology
  intro ν hν _ A X
  rintro (w|w) hw h'
  · have hn : w ∉ T₀ := fun h => hw (hsub w (hT h))
    let w₀ : W := ⟨w,fun h => hn (hδ.1 h)⟩
    exact C.outsideLine_of_tame w (hv w₀) hν (hδ.tameLine C w₀ hn hν X)
  · exact (h' (inr_mem_kpArchimedeanPlaces w)).elim

include hT hsub in
theorem Units.outside [∀ w : Y, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : Y, MeasurableSpace (Subgroup.center ((B) w))]
    {m : ∀ w : Y, Measure (Subgroup.center ((L) w))} {p : ∀ w : Y, Measure (Subgroup.center ((B) w))}
    {f : ∀ w, (L) w → ℂ} {u : ∀ w, (B) w → ℂ}
    (h : hδ.Units C m p f u) (hn : C.CoverUnitsNormalized p T) :
    (∀ i ∉ Set.range v ∪ kpArchimedeanPlaces K, ∀ g, u i g ≠ 0 → g.right ∈ (J) i) ∧
    (∀ i ∉ Set.range v ∪ kpArchimedeanPlaces K, ∀ g ∈ C.datum.liftedLevel i, u i g = 1) := by
  have he (i) (hi : i ∉ Set.range v ∪ kpArchimedeanPlaces K) :
      i ∈ tame ∧ u i = kpTraceTailUnit C.datum C.ε.val i := by
    cases i with
    | inr w => exact (hi (Or.inr (inr_mem_kpArchimedeanPlaces w))).elim
    | inl w =>
      have hw : w ∉ T := fun hw => hi (Or.inl (hsub w hw))
      let w₀ : W := ⟨w,fun h => hw (hT (hδ.1 h))⟩
      exact ⟨hv w₀,(h w₀).2.trans ((C.correctedCoverUnit_trivial w (hv w₀) _ (hδ.2.2 w₀).1
        ((hδ.2.2 w₀).2 (fun h => hw (hT h)))).trans (hn w hw))⟩
  constructor
  · intro i hi g hg
    obtain ⟨ht,hu⟩ := he i hi
    rw [hu] at hg
    rw [adelicTameLinearLevel, ite_eq_left ht]
    exact of_not_not fun h => hg (ite_eq_right h)
  · intro i hi g hg
    obtain ⟨ht,hu⟩ := he i hi
    rw [hu]
    exact kpTraceTailUnit_on_level C.datum C.ε.val i ht g hg

end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData
