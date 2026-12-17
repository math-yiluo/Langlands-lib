import Langlands.Covering.KazhdanPatterson.KPTraceRealizedScales
import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryWordOperators

/-! # Assembling matched tensors with two auxiliary factors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open BaseChange JacquetLanglands kpTraceCentreCoordinates
open scoped NNReal KPTracePlace
variable (S₀ : Finset (Global.FinitePlace K)) (d : ∀ v : S₀, C.Component v.val)
local notation "i" => fun v : S₀ => (Sum.inl v.val : V)

/-- Insert scaled tests at a prescribed finite set. One auxiliary place allows
removal, another supplies the two cuspidality conditions, and a prescribed
place controls regularity of powers and projections. -/
def AuxiliaryAssemblyStatement : Prop :=
  ∀ [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))] [∀ w, MeasurableSpace (B w)]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {μᵥ : ∀ w : V, Measure (B w)} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ},
    C.TameOutside m p ξ η (S₀.disjSum Finset.univ) f u →
    (∀ w : NumberField.InfinitePlace K, C.LocalTest (.inr w) (f (.inr w)) (u (.inr w))) →
    kpTraceInfiniteMatch C (fun w => centerAverage (m w) (ξ w) (f w))
      (fun w => centerAverage (p w) (η w) (u w)) →
    kpTraceLinearArchSmooth f →
    letI := C.topology
    kpTraceArchConvolution D μᵥ C.ε.val u →
    ∀ (v₀ v₁ k : S₀) (a b : S₀ → ℝ≥0) (Q : S₀ → Prop) (x : ∀ v : S₀, (C.tracePlace (d v)).Test),
    v₁ ≠ v₀ → Q v₁ → (C.tracePlace (d v₀)).IntegralPair (x v₀) →
    (∀ g, (x k).1 g ≠ 0 → IsRegularSemisimple (g ^ n)) →
    (∀ y, (x k).2 y ≠ 0 → IsRegularSemisimple (projection (C.tracePlace (d k)).G y)) →
    (∀ v : S₀, @ScaledPair K _ _ n r _ hζ c C v.val (d v) (ms (i v)) (ps (i v))
      (m (i v)) (p (i v)) (ξ (i v)) (η (i v)) (a v) (b v) (Q v) (x v)) →
    let F := replaceFinite (Y := fun w => (L) w → ℂ) f (fun v : S₀ => C.selectedLinear (d v) (a v) (x v))
    let U := replaceFinite (Y := fun w => B w → ℂ) u (fun v : S₀ => C.selectedCover (d v) (b v) (x v))
    C.MatchedTensor m p ξ η (S₀.disjSum Finset.univ) F U ∧ C.AuxiliaryConditions S₀ μᵥ m p ξ η F U

private theorem constant_mul {X : Type} [TopologicalSpace X] {f : X → ℂ} (z : ℂ)
    (hf : IsLocallyConstant f) : IsLocallyConstant (z • f) := hf.comp (fun x => z * x)

theorem auxiliaryAssembly : C.AuxiliaryAssemblyStatement S₀ d := by
  let := C.topology
  let := C.group
  intro ms ps _ m p ξ η μᵥ f u ht hi hm hl hc v₀ v₁ k a b Q x hv hQ hx hf hu hs F U
  have hF (v : S₀) : F (i v) = C.selectedLinear (d v) (a v) (x v) :=
    replaceFinite_of_mem (Y := fun w => (L) w → ℂ) f (fun v : S₀ => C.selectedLinear (d v) (a v) (x v)) v.val v.property
  have hU (v : S₀) : U (i v) = C.selectedCover (d v) (b v) (x v) :=
    replaceFinite_of_mem (Y := fun w => B w → ℂ) u (fun v : S₀ => C.selectedCover (d v) (b v) (x v)) v.val v.property
  have tail : C.TameOutside m p ξ η (S₀.disjSum Finset.univ) F U := by
    rintro (v | w) hw
    · have hv' : v ∉ S₀ := fun h => hw (Finset.inl_mem_disjSum.mpr h)
      dsimp only [F,U]
      erw [replaceFinite_of_notMem _ _ v hv',replaceFinite_of_notMem _ _ v hv']
      exact ht _ hw
    · exact False.elim (hw (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)))
  let favg := fun w : V => centerAverage (m w) (ξ w) (F w)
  let uavg := fun w : V => centerAverage (p w) (η w) (U w)
  have sel (v : S₀) : C.SelectedTest v.val (Q v) False (F (i v))
      (favg (i v)) (U (i v)) (uavg (i v)) := by
    dsimp only [favg,uavg]
    rw [hF,hU]
    exact (hs v).2.2.1
  constructor
  · refine ⟨tail,?_,?_,hm⟩
    · rintro (v|w) hw
      · exact (sel ⟨v,Finset.inl_mem_disjSum.mp hw⟩).1
      · exact hi w
    · exact fun v hw => (sel ⟨v,Finset.inl_mem_disjSum.mp hw⟩).2.2.2.1
  refine ⟨v₀.val,k.val,d v₀,a v₀,b v₀,x v₀,v₀.property,k.property,?_,hx,hF v₀,hU v₀,(hs v₀).2.2.2,?_⟩
  · refine ⟨hl,hc,?_,v₁.val,fun e => hv (Subtype.ext e),?_⟩
    · intro v
      by_cases h : v ∈ S₀
      · exact ⟨(sel ⟨v,h⟩).2.1,(sel ⟨v,h⟩).2.2.1⟩
      obtain ⟨hT,_,_,hL,hB⟩ := tail (.inl v) (fun e => h (Finset.inl_mem_disjSum.mp e))
      rw [hL,hB]
      exact ⟨constant_mul _ (kpTraceLinearTailUnit_test (r := r+1) v).1,
        constant_mul _ (C.tameUnit_test v hT).1⟩
    · have s := sel v₁
      rw [eq_true hQ] at s
      exact ⟨_,_,s⟩
  · erw [hF k,hU k]
    exact C.selected_regular (d k) _ _ _ hf hu

end KPTraceCoverData
end Langlands.KazhdanPatterson
