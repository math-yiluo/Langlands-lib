import Langlands.Covering.KazhdanPatterson.KPTraceLocalDistribution

/-! # The product of finite distributions on the corrected spectrum -/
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
local notation "Y" => KTheory.NumberFieldPlace K

/-- A group with Haar measure and coordinates in a single local covering group. -/
structure TraceChart (i : KTheory.NumberFieldPlace K) where
  G : Type
  [grp : Group G]
  [top : TopologicalSpace G]
  [tg : IsTopologicalGroup G]
  [t2 : T2Space G]
  [lc : LocallyCompactSpace G]
  [td : TotallyDisconnectedSpace G]
  [sc : SecondCountableTopology G]
  [ms : MeasurableSpace G]
  [bor : BorelSpace G]
  μ : Measure G
  [haar : μ.IsHaarMeasure]
  e : G ≃* (B) i
  he : letI := C.topology; IsHomeomorph e

attribute [local instance] TraceChart.grp TraceChart.top TraceChart.tg TraceChart.t2 TraceChart.lc
  TraceChart.td TraceChart.sc TraceChart.ms TraceChart.bor TraceChart.haar

variable {m : ℕ} (v : Fin m ↪ KTheory.NumberFieldPlace K)

/-- A product of distribution values in fixed coordinates, with local isotypic witnesses. -/
def DistributionBlock (d : ∀ i, C.TraceChart (v i)) :
    letI := C.topology
    ∀ {ν : Measure Q}, IsKPQuotientRightInvariant C.datum C.rationalLift ν →
      Submodule ℂ (Lp ℂ 2 ν) → (∀ i, (B) i → ℂ) → ℂ → Prop := by
  let := C.topology
  intro ν hν X u a
  exact ∃ b : Fin m → ℂ, (∀ i, C.LocalDistribution (v i) (d i).μ (d i).e hν X (u (v i)) (b i)) ∧
    (∏ i, b i) = a

/-- Extract simultaneous models and compact tests for summand compression. -/
theorem DistributionBlock.models {d : ∀ i, C.TraceChart (v i)} :
    letI := C.topology
    ∀ {ν : Measure Q} {hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν}
      {X : Submodule ℂ (Lp ℂ 2 ν)} {u : ∀ i, (B) i → ℂ} {a : ℂ},
    C.DistributionBlock v d hν X u a →
    ∃ (U : Fin m → Type) (_ : ∀ i, AddCommGroup (U i)) (_ : ∀ i, Module ℂ (U i))
      (π : ∀ i, Representation ℂ (d i).G (U i)) (ha : ∀ i, IsAdmissible (π i))
      (f : ∀ i, SchwartzBruhat (d i).G),
    (∀ i, (π i).IsIrreducible ∧ IsKPL2RightTranslationIsotypic ν hν (π i)
      ((C.datum.localEmbedding (v i)).comp (d i).e.toMonoidHom) X) ∧
    (∀ i x, u (v i) ((d i).e x) = f i x) ∧
    (∏ i, Character.distribution (d i).μ (π i) (ha i) (f i)) = a := by
  let := C.topology
  rintro ν hν X u a ⟨b,hb,rfl⟩
  unfold LocalDistribution at hb
  choose U g m₁ π ha f hf using hb
  exact ⟨U,g,m₁,π,ha,f,fun i => ⟨(hf i).1,(hf i).2.1⟩,fun i => (hf i).2.2.1,
    Finset.prod_congr rfl fun i _ => (hf i).2.2.2⟩

private theorem prod_extend {P : Type} {S T : Finset P} (h : S ⊆ T) (f : S → ℂ) :
    (∏ i : T, if hi : i.val ∈ S then f ⟨i.val,hi⟩ else 1) = ∏ i, f i := by
  let g := fun x => if hx : x ∈ S then f ⟨x,hx⟩ else 1
  change (∏ i : T, g i.val) = _
  rw [Finset.prod_coe_sort, ← Finset.prod_subset h (f := g) (fun i _ hi => dite_eq_right hi),
    ← Finset.prod_coe_sort]
  exact Finset.prod_congr rfl fun i _ => dite_eq_left i.property

variable {V : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "E" => fun z : V => (kpFinitePlaceTwistedCocycle hζ z.val c C.hc C.ρ).Extension
local notation "j" => fun z : V => kpFinitePlaceTwistedAdelicEmbedding hζ z.val c C.hc C.ρ C.hJ C.s C.hs
local notation "i₀" => fun w : Global.FinitePlace K => (Sum.inl w : KTheory.NumberFieldPlace K)

namespace CorrectedPlaces
variable {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)}
  {hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n}
  {δ : ∀ w : {v // v ∉ V}, (kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ).Extension →*
    rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion}
  (hδ : C.CorrectedPlaces Ω V T₀ hv δ)

private local instance (w : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K w).Completion) :=
  Fintype.ofFinite _

private theorem chart
    [∀ z : V, TopologicalSpace ((E) z)] [∀ z, IsTopologicalGroup ((E) z)]
    [∀ z, T2Space ((E) z)] [∀ z, LocallyCompactSpace ((E) z)] [∀ z, TotallyDisconnectedSpace ((E) z)]
    [∀ z, MeasurableSpace ((E) z)] [∀ z, BorelSpace ((E) z)]
    (μ : ∀ z, Measure ((E) z)) [∀ z, (μ z).IsHaarMeasure]
    [∀ i : Y, MeasurableSpace (Subgroup.center ((B) i))]
    (p : ∀ i : Y, Measure (Subgroup.center ((B) i))) (b : V → ℝ≥0) (hb : ∀ z, 0 < b z)
    (w : Global.FinitePlace K) :
    letI := C.topology
    letI := C.group
    ∀ [∀ i : Y, BorelSpace (Subgroup.center ((B) i))] [∀ i, (p i).IsHaarMeasure],
    (∀ z : V, IsHomeomorph (C.traceLocalEquiv z.val).symm) →
    ∃ (d : C.TraceChart ((i₀) w)) (a : ℂ), a ≠ 0 ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A)
      (f : ∀ z : V, SchwartzBruhat ((E) z)) (u : ∀ i, (B) i → ℂ),
    (∀ z : V, u ((i₀) z.val) = C.kpTraceSelectedFactor z.val (b z) (f z)) →
    (∀ z : W, u ((i₀) z.val) = C.correctedCoverUnit z.val (p ((i₀) z.val)) (hδ.2.2 z).1.equiv) →
    C.LocalDistribution ((i₀) w) d.μ d.e hν X.val (u ((i₀) w))
      (a * (if hw : w ∈ V then kpIsotypicCharacter (μ ⟨w,hw⟩) hν ((j) ⟨w,hw⟩) X.val (f ⟨w,hw⟩) else 1)) := by
  let := C.topology
  let := C.group
  intro _ _ ht
  obtain ⟨_,_,_,ht₂,hsc,_,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  have : T2Space ((B) ((i₀) w)) := ht₂ _
  by_cases hw : w ∈ V
  · let z : V := ⟨w,hw⟩
    have he := ht z
    let e := (C.traceLocalEquiv z.val).symm
    let t : (B) ((i₀) z.val) ≃ₜ* (E) z :=
      ⟨e,he.continuous,e.toEquiv.continuous_symm_iff.mpr he.isOpenMap⟩
    have : SecondCountableTopology ((B) ((i₀) z.val)) := hsc _
    have : SecondCountableTopology ((E) z) := t.symm.toHomeomorph.secondCountableTopology
    let d : C.TraceChart ((i₀) w) :=
      { G := (E) z, μ := μ z, e := C.traceLocalEquiv z.val,
        he := t.symm.isHomeomorph }
    have hn : (b z : ℂ) ≠ 0 := by exact_mod_cast (hb z).ne'
    refine ⟨d,b z,hn,?_⟩
    intro ν hν _ A X f u h _
    rw [dite_eq_left hw, h z]
    exact C.selectedDistribution z.val (μ z) (b z) (f z) he hν X.property.2.1
  · let z : W := ⟨w,hw⟩
    let D := C.tameSplit z.val (hv z)
    let F := (HeightOneSpectrum.adicAbv K z.val).Completion
    let := D.topology
    have := D.isTopologicalGroup
    have := LocalFieldTopology.generalLinear_t2Space F (r+1)
    have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    have := D.t2Space
    have := D.locallyCompactSpace
    have := D.totallyDisconnectedSpace
    have := localSplit_secondCountableTopology ((σ₀) z) D
    let : MeasurableSpace ((σ₀) z).Extension := borel _
    have : BorelSpace ((σ₀) z).Extension := ⟨rfl⟩
    let d : C.TraceChart ((i₀) w) :=
      { G := ((σ₀) z).Extension, μ := Measure.haar, e := hδ.coordinate C z,
        he := hδ.coordinate_homeo C z }
    obtain ⟨a,ha,hd⟩ := hδ.unitDistribution C z (p ((i₀) z.val)) Measure.haar
    refine ⟨d,a,ha,?_⟩
    intro ν hν _ A X f u _ h
    rw [dite_eq_right hw,mul_one,h z]
    exact hd hν X

/-- The charts and the nonzero multiplier are independent of the tests and summands. -/
theorem exists_distributionBlock {T : Finset (Global.FinitePlace K)} (hT : T₀ ⊆ T)
    [∀ z : V, TopologicalSpace ((E) z)] [∀ z, IsTopologicalGroup ((E) z)]
    [∀ z, T2Space ((E) z)] [∀ z, LocallyCompactSpace ((E) z)] [∀ z, TotallyDisconnectedSpace ((E) z)]
    [∀ z, MeasurableSpace ((E) z)] [∀ z, BorelSpace ((E) z)]
    (μ : ∀ z, Measure ((E) z)) [∀ z, (μ z).IsHaarMeasure]
    [∀ i : Y, MeasurableSpace (Subgroup.center ((B) i))]
    (p : ∀ i : Y, Measure (Subgroup.center ((B) i))) (b : V → ℝ≥0) (hb : ∀ z, 0 < b z) :
    letI := C.topology
    letI := C.group
    ∀ [∀ i : Y, BorelSpace (Subgroup.center ((B) i))] [∀ i, (p i).IsHaarMeasure],
    (∀ z : V, IsHomeomorph (C.traceLocalEquiv z.val).symm) →
    ∃ (l : ℕ) (v : Fin l ↪ Y), (∀ i, v i ∉ kpArchimedeanPlaces K) ∧
      (∀ w ∈ T, Sum.inl w ∈ Set.range v) ∧
    ∃ (d : ∀ i, C.TraceChart (v i)) (a : ℂ), a ≠ 0 ∧
    ∀ {ν : Measure Q} (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      {A : Set (Submodule ℂ (Lp ℂ 2 ν))} (X : hδ.traceIndex C hν A)
      (f : ∀ z : V, SchwartzBruhat ((E) z)) (u : ∀ i, (B) i → ℂ),
    (∀ z : V, u ((i₀) z.val) = C.kpTraceSelectedFactor z.val (b z) (f z)) →
    (∀ z : W, u ((i₀) z.val) = C.correctedCoverUnit z.val (p ((i₀) z.val)) (hδ.2.2 z).1.equiv) →
    C.DistributionBlock v d hν X.val u (a * C.isotypicProduct μ hν X.val f) := by
  let := C.topology
  let := C.group
  intro _ _ ht
  choose d a ha using fun w => chart C hδ μ p b hb w ht
  let e := T.equivFin.symm
  let v : Fin T.card ↪ Y := ⟨fun i => Sum.inl (e i).val,fun _ _ h =>
    e.injective (Subtype.ext (Sum.inl.inj h))⟩
  refine ⟨T.card,v,fun i => inl_notMem_kpArchimedeanPlaces (e i).val,?_,
    fun i => d (e i).val,∏ i, a (e i).val,Finset.prod_ne_zero_iff.mpr (fun i _ => (ha (e i).val).1),?_⟩
  · intro w hw
    obtain ⟨i,hi⟩ := e.surjective ⟨w,hw⟩
    exact ⟨i,congrArg (fun z : T => (i₀) z.val) hi⟩
  intro ν hν _ A X f u h₁ h₂
  let χ := fun z : V => kpIsotypicCharacter (μ z) hν ((j) z) X.val (f z)
  let χ₀ := fun z : T => if hz : z.val ∈ V then χ ⟨z.val,hz⟩ else 1
  refine ⟨fun i => a (e i).val * χ₀ (e i),fun i => (ha (e i).val).2 hν X f u h₁ h₂,?_⟩
  rw [Finset.prod_mul_distrib, Equiv.prod_comp e χ₀]
  exact congrArg ((∏ i, a (e i).val) * ·) (prod_extend (hδ.1.trans hT) χ)

end CorrectedPlaces
end Langlands.KazhdanPatterson.KPTraceCoverData
