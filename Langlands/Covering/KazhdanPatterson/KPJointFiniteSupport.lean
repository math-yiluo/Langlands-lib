import Langlands.Covering.KazhdanPatterson.KPJointScalarTest
import Langlands.Covering.KazhdanPatterson.KPArchCommonLevel
import Langlands.Covering.KazhdanPatterson.KPTraceLevelConvolution

/-! # Compact support and local constancy of the finite joint factors -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Global KTheory BaseChange KPArchRadial Filter
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open private cofinite_sum from Langlands.Covering.KazhdanPatterson.KPArchCommonLevel
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0}
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
local notation "D" => C.datum
local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => FinitePlace K
local notation "L" => fun w : V => GeneralLinear 2 (placeCompletion K w)
local notation "E" => fun w : V => ((D).localCocycle w).Extension
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) 2

/-- The factors agree with the full compact units at almost all finite places. -/
def kpJointFiniteUnits (C : KPTraceCoverData hζ 2 0)
    (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ) : Prop :=
  ∀ᶠ v in cofinite, f v = kpTraceLinearTailUnit (.inl v) ∧ u v = kpTraceTailUnit C.datum C.ε.val (.inl v)

theorem kpJointFiniteUnits.selected (C : KPTraceCoverData hζ 2 0) (S : Finset (FinitePlace K))
    (l : ∀ v : S, GeneralLinear 2 (HeightOneSpectrum.adicAbv K v.val).Completion → ℂ)
    (t : ∀ v : S, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ) :
    kpJointFiniteUnits C (kpJointFiniteLinear S l) (kpJointFiniteCover C S t) := by
  filter_upwards [S.finite_toSet.eventually_cofinite_notMem] with v hv
  exact ⟨dite_eq_right hv,dite_eq_right hv⟩

private def extendLinear (f : ∀ v : W, (L) (.inl v) → ℂ) : ∀ w : V, (L) w → ℂ
  | .inl v => f v
  | .inr _ => 0
private def extendCover (C : KPTraceCoverData hζ 2 0)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ) :
    ∀ w : V, (C.datum.localCocycle w).Extension → ℂ
  | .inl v => u v
  | .inr _ => 0

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

private theorem kpJointFiniteUnits.factors (ht : kpJointFiniteUnits C f u) (h : kpJointFiniteData C f u)
    (hs : kpJointFiniteSchwartz C f u) :
    kpTraceTensorFactors D C.ε.val (extendLinear f) (extendCover C u) := by
  have hall : ∀ᶠ w : V in cofinite, extendLinear f w = kpTraceLinearTailUnit w ∧
      extendCover C u w = kpTraceTailUnit D C.ε.val w := cofinite_sum ht
  have hJ := eventually_adelicTameLinearLevel_eq (K := K) n 2
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  · rintro (v|v)
    · exact (hs v).1.1.continuous
    · exact continuous_const
  · rintro (v|v)
    · exact (hs v).1.2
    · exact HasCompactSupport.zero
  · filter_upwards [hall,hJ] with w hw hl g
    rw [hw.1, kpTraceLinearTailUnit, hl]
  · rintro (v|v)
    · exact h.2.1 v
    · intro b g
      simp [extendCover]
  · filter_upwards [hall,hJ] with w hw hl g hg
    obtain ⟨ha,hg⟩ := ((D).mem_liftedLevel_iff w g).mp hg
    rw [hl] at hg
    rw [hw.2,kpTraceTailUnit,ite_eq_left hg,ha,map_one,inv_one,Units.val_one]
  · rintro (v|v)
    · exact (hs v).2.1.continuous
    · exact continuous_const
  · rintro (v|v)
    · exact (hs v).2.2
    · exact HasCompactSupport.zero
  · filter_upwards [hall,hJ] with w hw hl g hg
    rw [hl]
    by_contra hn
    exact hg (by rw [hw.2,kpTraceTailUnit,ite_eq_right hn])

private theorem local_levels {ι : Type} {G : ι → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, IsTopologicalGroup (G i)] {J₀ : ∀ i, Subgroup (G i)} {b : ∀ i, G i → ℂ}
    (hs : ∀ i, IsLocallyConstant (b i) ∧ HasCompactSupport (b i))
    (ht : ∀ᶠ i in cofinite, ∀ k ∈ J₀ i, ∀ g, b i (g*k) = b i g) :
    HasLocalRightLevels J₀ (fun _ : Unit => b) := by
  constructor
  · intro i
    obtain ⟨N,ho,h1,hN⟩ := kpTrace_local_right_level (hs i).1 (hs i).2
    filter_upwards [ho.mem_nhds h1] with k hk _ g
    exact hN g k hk
  · filter_upwards [ht] with i hi k hk _ g
    exact hi k hk g

theorem kpJointFiniteUnits.tensors (ht : kpJointFiniteUnits C f u) (h : kpJointFiniteData C f u)
    (hs : kpJointFiniteSchwartz C f u) :
    (IsLocallyConstant (finiteLinearTensor f) ∧ HasCompactSupport (finiteLinearTensor f)) ∧
    IsLocallyConstant (finiteCoverTensor D C.ε.val⁻¹ u) ∧ HasCompactSupport (finiteCoverTensor D C.ε.val⁻¹ u) := by
  have hf := ht.factors h hs
  refine ⟨⟨?_,finiteLinearTensor_compact (n := n) (extendLinear f) hf.2.1 hf.2.2.1⟩,?_,
    finiteCoverTensor_compact D C.levels C.proj hf.2.2.2.1 hf.2.2.2.2.2.1 hf.2.2.2.2.2.2⟩
  · have hl : HasLocalRightLevels (fun v : W => J (.inl v)) (fun _ : Unit => f) := by
      apply local_levels (fun v => (hs v).1)
      filter_upwards [Sum.inl_injective.tendsto_cofinite.eventually hf.2.2.1] with v hv k hk g
      change extendLinear f (.inl v) (g*k) = extendLinear f (.inl v) g
      rw [hv,hv,(J (.inl v)).mul_mem_cancel_right hk]
    exact (finiteLinearTensor_level (n := n) hl).locallyConstant ()
  · have hl : HasLocalRightLevels (fun v : W => (D).liftedLevel (.inl v)) (fun _ : Unit => u) := by
      apply local_levels (fun v => (hs v).2)
      filter_upwards [Sum.inl_injective.tendsto_cofinite.eventually (hf.levelUnit D)] with v hv k hk g
      exact hv.right g k hk
    exact (finiteCoverTensor_level D C.levels C.proj (u := fun _ : Unit => extendCover C u)
      (fun _ => hf.2.2.2.1) hl).locallyConstant ()

end Langlands.KazhdanPatterson
