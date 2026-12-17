import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryFamily
import Langlands.Covering.KazhdanPatterson.KPTraceSelectedTensor

/-! # Preserving operator regularity when a second auxiliary place varies -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory NumberField IsDedekindDomain Filter
open HarmonicAnalysis HarmonicAnalysis.Distribution kpTraceCentreCoordinates
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal Classical KPTracePlace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Local replacement commutes with a word supported away from that coordinate. -/
theorem kpTraceInsertWordAt.update {W ι : Type*} [DecidableEq ι] {X : W → Type*}
    [∀ w, MeasurableSpace (X w)] {G : ι → Type*} [∀ v, Group (G v)]
    (ν : ∀ w, Measure (X w)) (i : W → ι) (a : ∀ w, X w → G (i w)) (b : ∀ w, X w → ℂ)
    (l : List W) (u : ∀ v, G v → ℂ) (v : ι) (g : G v → ℂ) (hv : ∀ w ∈ l, i w ≠ v) :
    kpTraceInsertWordAt ν i a b l (Function.update u v g) =
      Function.update (kpTraceInsertWordAt ν i a b l u) v g := by
  induction l with
  | nil => rfl
  | cons w l ih =>
    have hn := hv w List.mem_cons_self
    change kpTraceInsertAt (ν w) (i w) (a w) (b w)
      (kpTraceInsertWordAt ν i a b l (Function.update u v g)) =
      Function.update (kpTraceInsertAt (ν w) (i w) (a w) (b w) (kpTraceInsertWordAt ν i a b l u)) v g
    rw [ih (fun t ht => hv t (List.mem_cons_of_mem w ht)), kpTraceInsertAt,
      Function.update_of_ne hn, kpTraceInsertAt, Function.update_comm hn.symm]

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)

/-- Archimedean regularity, finite local constancy, and a matched supercuspidal
pair away from the variable place. -/
def AuxiliaryRegularity (v : Global.FinitePlace K) [∀ i, MeasurableSpace (B i)]
    (μᵥ : ∀ i : V, Measure (B i)) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  letI := C.topology
  kpTraceLinearArchSmooth f ∧ kpTraceArchConvolution D μᵥ C.ε.val u ∧
  (∀ w : Global.FinitePlace K, IsLocallyConstant (f (.inl w)) ∧ IsLocallyConstant (u (.inl w))) ∧
  ∃ w : Global.FinitePlace K, w ≠ v ∧ ∃ g k, C.SelectedTest w True False (f (.inl w)) g (u (.inl w)) k

theorem AuxiliaryRegularity.regular {v : Global.FinitePlace K}
    [∀ i, MeasurableSpace (B i)] {μᵥ : ∀ i : V, Measure (B i)}
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (h : C.AuxiliaryRegularity v μᵥ f u) :
    kpTraceLinearRegularity f ∧ C.CoverRegularity μᵥ u := by
  let := C.topology
  obtain ⟨hl,hc,hlc,w,_,_,_,hs⟩ := h
  obtain ⟨ha,hb⟩ := hs.2.2.2.2.1 trivial
  exact ⟨⟨hl,fun y => (hlc y).1,w,ha⟩,fun y => (hlc y).2,hc,w,hb⟩

/-- Both operator regularity conditions hold for arbitrary tests at the variable place. -/
def AuxiliaryRegularityStatement : Prop :=
  ∀ {v : Global.FinitePlace K} (d : C.Component v) [∀ i, MeasurableSpace (B i)]
    {μᵥ : ∀ i : V, Measure (B i)} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ},
    C.AuxiliaryRegularity v μᵥ f u → ∀ (a e : ℝ≥0) (g : SchwartzBruhat (C.tracePlace d).Lin) (k : SchwartzBruhat (C.tracePlace d).E),
    kpTraceLinearRegularity (C.varyLinear d a f g) ∧ C.CoverRegularity μᵥ (C.varyCover d e u k)

theorem auxiliaryRegularity : C.AuxiliaryRegularityStatement := by
  intro v d _ μᵥ f u h a e g k
  let := C.topology
  apply AuxiliaryRegularity.regular C (v := v)
  obtain ⟨hl,hc,hlc,w,hw,g',k',hs⟩ := h
  unfold AuxiliaryRegularity varyLinear varyCover
  refine ⟨?_,?_,?_,w,hw,g',k',?_⟩
  · intro t
    erw [Function.update_of_ne (show (Sum.inr t : V) ≠ .inl v by simp)]
    exact hl t
  · intro t
    erw [Function.update_of_ne (show (Sum.inr t : V) ≠ .inl v by simp)]
    exact hc t
  · intro t
    by_cases ht : t = v
    · subst t
      erw [Function.update_self, Function.update_self]
      let : TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension := d.D.topology
      let : IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension := d.D.isTopologicalGroup
      let : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) := (C.tracePlace d).roots
      have hj := C.isHomeomorph_twisted v d.D
      let z := kpTraceProjectedFactor (inl (C.tracePlace d).G) (C.tracePlace d).ε.val k
      exact ⟨g.locallyConstant.comp (fun y => (a : ℂ) * y),
        (z.locallyConstant.comp_continuous hj.continuous).comp (fun y => (e : ℂ) * y)⟩
    have hn : (Sum.inl t : V) ≠ .inl v := fun he => ht (Sum.inl.inj he)
    erw [Function.update_of_ne hn, Function.update_of_ne hn]
    exact hlc t
  · have hn : (Sum.inl w : V) ≠ .inl v := fun he => hw (Sum.inl.inj he)
    erw [Function.update_of_ne hn, Function.update_of_ne hn]
    exact hs

end KPTraceCoverData
end Langlands.KazhdanPatterson
