import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceHaar
import Langlands.Global.ArchimedeanGL

/-! # The finite product of selected completions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global hiding InfinitePlace
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open Langlands.LocalFactor.Archimedean (complexStandardMeasure)
open _root_.MeasureTheory
open NumberField (InfinitePlace InfiniteAdeleRing mixedEmbedding)
open NumberField.InfinitePlace NumberField.InfinitePlace.Completion
open scoped Classical

attribute [local instance] completionMeasurableSpace completionBorelSpace completionSecondCountable

universe u

variable {K : Type u} [Field K] [NumberField K]

local notation "RealPlace" => Subtype (IsReal : InfinitePlace K → Prop)
local notation "ComplexPlace" => Subtype (IsComplex : InfinitePlace K → Prop)

/-- The infinite places and the finite places of the selected set. -/
abbrev KPSelectedProductIndex (S : Finset (FinitePlace K)) := InfinitePlace K ⊕ ↥S

/-- The completion at one coordinate of the selected Haar product. -/
def KPSelectedProductCompletion (S : Finset (FinitePlace K)) :
    KPSelectedProductIndex S → Type u
  | .inl w => w.Completion
  | .inr v => FiniteCompletion K v.1

variable (S : Finset (FinitePlace K))

instance kpSelectedProductNormedField : ∀ i, NormedField (KPSelectedProductCompletion S i)
  | .inl w => inferInstanceAs (NormedField w.Completion)
  | .inr v => inferInstanceAs (NormedField (FiniteCompletion K v.1))

instance kpSelectedProductMeasurableSpace (i : KPSelectedProductIndex S) :
    MeasurableSpace (KPSelectedProductCompletion S i) :=
  borel _

instance kpSelectedProductBorelSpace (i : KPSelectedProductIndex S) :
    BorelSpace (KPSelectedProductCompletion S i) :=
  ⟨rfl⟩

private local instance infiniteCompletionMeasurable (w : InfinitePlace K) :
    MeasurableSpace w.Completion :=
  borel _

private local instance infiniteCompletionBorel (w : InfinitePlace K) :
    BorelSpace w.Completion :=
  ⟨rfl⟩

private local instance infiniteCompletionSecondCountable (w : InfinitePlace K) :
    SecondCountableTopology w.Completion := by
  by_cases hw : w.IsReal
  · exact (isometryEquivRealOfIsReal hw).toHomeomorph.secondCountableTopology
  · exact (isometryEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)).toHomeomorph
      |>.secondCountableTopology

instance kpSelectedProductSecondCountable :
    ∀ i, SecondCountableTopology (KPSelectedProductCompletion S i)
  | .inl w => infiniteCompletionSecondCountable w
  | .inr v => completionSecondCountable K v.1

/-- Lebesgue measure at a real place and twice plane Lebesgue measure at a complex place,
transported to the completion. -/
def kpSelectedInfiniteHaar (w : InfinitePlace K) : Measure w.Completion :=
  if hw : w.IsReal then (volume : Measure ℝ).map (isometryEquivRealOfIsReal hw).symm
  else complexStandardMeasure.measure.map
    (isometryEquivComplexOfIsComplex (not_isReal_iff_isComplex.mp hw)).symm

omit [NumberField K] in
theorem sigmaFinite_kpSelectedInfiniteHaar (w : InfinitePlace K) :
    SigmaFinite (kpSelectedInfiniteHaar w) := by
  by_cases hw : w.IsReal
  · rw [kpSelectedInfiniteHaar, dite_eq_left hw]
    exact (isometryEquivRealOfIsReal hw).symm.toHomeomorph.toMeasurableEquiv.sigmaFinite_map
  · rw [kpSelectedInfiniteHaar, dite_eq_right hw]
    exact (isometryEquivComplexOfIsComplex
      (not_isReal_iff_isComplex.mp hw)).symm.toHomeomorph.toMeasurableEquiv.sigmaFinite_map

/-- The coordinate measures of the selected Haar product. -/
def kpSelectedProductHaar (ν : ∀ v : S, Measure (FiniteCompletion K v.1)) :
    ∀ i : KPSelectedProductIndex S, Measure (KPSelectedProductCompletion S i)
  | .inl w => kpSelectedInfiniteHaar w
  | .inr v => ν v

instance kpSelectedProductHaar_sigmaFinite (ν : ∀ v : S, Measure (FiniteCompletion K v.1))
    [∀ v, SigmaFinite (ν v)] : ∀ i, SigmaFinite (kpSelectedProductHaar S ν i)
  | .inl w => sigmaFinite_kpSelectedInfiniteHaar w
  | .inr v => inferInstanceAs (SigmaFinite (ν v))

private def infiniteMixedHomeomorph (K : Type u) [Field K] :
    InfiniteAdeles K ≃ₜ mixedEmbedding.mixedSpace K where
  toEquiv := (InfiniteAdeleRing.ringEquiv_mixedSpace K).toEquiv
  continuous_toFun := continuous_infiniteAdeleCoordinates K
  continuous_invFun := continuous_infiniteAdeleCoordinates_symm K

/-- Join the selected finite coordinates and the infinite completion coordinates into
a single tuple. -/
def kpSelectedProductCoordinates :
    (mixedEmbedding.mixedSpace K × (∀ v : S, FiniteCompletion K v.1)) ≃ₜ
      (∀ i : KPSelectedProductIndex S, KPSelectedProductCompletion S i) :=
  ((infiniteMixedHomeomorph K).symm.prodCongr (Homeomorph.refl _)).trans
    (Homeomorph.sumPiEquivProdPi (InfinitePlace K) ↥S (KPSelectedProductCompletion S)).symm

@[simp]
theorem kpSelectedProductCoordinates_inl
    (x : mixedEmbedding.mixedSpace K × (∀ v : S, FiniteCompletion K v.1)) (w : InfinitePlace K) :
    kpSelectedProductCoordinates S x (.inl w) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace K).symm x.1 w :=
  rfl

@[simp]
theorem kpSelectedProductCoordinates_inr
    (x : mixedEmbedding.mixedSpace K × (∀ v : S, FiniteCompletion K v.1)) (v : S) :
    kpSelectedProductCoordinates S x (.inr v) = x.2 v :=
  rfl

private def realComplexPlaceEquiv : RealPlace ⊕ ComplexPlace ≃ InfinitePlace K :=
  (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight
    fun _ => not_isReal_iff_isComplex.symm)).trans (Equiv.sumCompl IsReal)

private local instance infiniteAdelesMeasurable : MeasurableSpace (InfiniteAdeles K) :=
  inferInstanceAs (MeasurableSpace (∀ w : InfinitePlace K, w.Completion))

private theorem measurePreserving_infiniteMixedHomeomorph_symm :
    MeasurePreserving (infiniteMixedHomeomorph K).symm
      ((Measure.pi fun _ : RealPlace => (volume : Measure ℝ)).prod
        (Measure.pi fun _ : ComplexPlace => complexStandardMeasure.measure))
      (Measure.pi kpSelectedInfiniteHaar) := by
  let e := realComplexPlaceEquiv (K := K)
  have (w : InfinitePlace K) := sigmaFinite_kpSelectedInfiniteHaar w
  let R (w : RealPlace) (x : ℝ) : (e (.inl w)).Completion :=
    (isometryEquivRealOfIsReal w.2).symm x
  let C (w : ComplexPlace) (x : ℂ) : (e (.inr w)).Completion :=
    (isometryEquivComplexOfIsComplex w.2).symm x
  have hR : ∀ w : RealPlace, MeasurePreserving (R w) volume (kpSelectedInfiniteHaar (e (.inl w))) := by
    intro w
    refine ⟨(isometryEquivRealOfIsReal w.2).symm.continuous.measurable, ?_⟩
    change (volume : Measure ℝ).map (isometryEquivRealOfIsReal w.2).symm = kpSelectedInfiniteHaar w.1
    rw [kpSelectedInfiniteHaar, dite_eq_left w.2]
  have hC : ∀ w : ComplexPlace, MeasurePreserving (C w) complexStandardMeasure.measure
      (kpSelectedInfiniteHaar (e (.inr w))) := by
    intro w
    refine ⟨(isometryEquivComplexOfIsComplex w.2).symm.continuous.measurable, ?_⟩
    change complexStandardMeasure.measure.map (isometryEquivComplexOfIsComplex w.2).symm =
      kpSelectedInfiniteHaar w.1
    rw [kpSelectedInfiniteHaar, dite_eq_right (not_isReal_iff_isComplex.mpr w.2)]
  have hblocks := (measurePreserving_pi _ _ hR).prod (measurePreserving_pi _ _ hC)
  have hjoin := measurePreserving_sumPiEquivProdPi_symm (fun i => kpSelectedInfiniteHaar (e i))
  have hindex := measurePreserving_piCongrLeft kpSelectedInfiniteHaar e
  change MeasurePreserving (fun x : mixedEmbedding.mixedSpace K => fun w : InfinitePlace K =>
    (infiniteMixedHomeomorph K).symm x w) _ _
  convert hindex.comp (hjoin.comp hblocks) using 1
  funext x w
  obtain ⟨v, rfl⟩ := e.surjective w
  rw [Function.comp_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  cases v with
  | inl v => exact infiniteAdeleCoordinates_symm_real K x v.1 v.2
  | inr v => exact infiniteAdeleCoordinates_symm_complex K x v.1 v.2

/-- The selected Haar measure becomes the product of the coordinate measures over the selected
infinite and finite completions. -/
def KPSelectedPlaceProductStatement (ν : ∀ v : S, Measure (FiniteCompletion K v.1)) : Prop :=
  (∀ v, SigmaFinite (ν v)) →
  MeasurePreserving (kpSelectedProductCoordinates S)
    (kpSelectedPlaceMeasure ν) (Measure.pi (kpSelectedProductHaar S ν))

theorem measurePreserving_kpSelectedProductCoordinates
    (ν : ∀ v : S, Measure (FiniteCompletion K v.1)) : KPSelectedPlaceProductStatement S ν := by
  intro hν
  have hinf := measurePreserving_infiniteMixedHomeomorph_symm (K := K)
  have hfin := MeasurePreserving.id (Measure.pi ν)
  exact (measurePreserving_sumPiEquivProdPi_symm (kpSelectedProductHaar S ν)).comp (hinf.prod hfin)

end Langlands.KazhdanPatterson
