import Langlands.Covering.KazhdanPatterson.KPJointFiniteSupport
import Langlands.Covering.KazhdanPatterson.KPJointSplitTest
import Langlands.Covering.KazhdanPatterson.KPArchJointCoordinates

/-! # Assembly of continuous compactly supported joint tests -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Global KTheory BaseChange JacquetLanglands TraceFormula KPArchRadial
open scoped Classical
attribute [local instance] trivialCoefficientAction

namespace KPArchRadial.ProductAssembly
variable {G B E : Type*} [Group G] [Group B] [Group E]
    [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace E] (q : ProductAssembly G B E)

/-- The pullback along product assembly separates into two specified factors. -/
def Factors (k : E → ℂ) (a : G → ℂ) (b : B → ℂ) : Prop :=
  ∀ g y, k (q.hom (g,y)) = a g * b y

variable {q} in
theorem Factors.test [T2Space E] {k : E → ℂ} {a : G → ℂ} {b : B → ℂ}
    (h : q.Factors k a b) (ha : Continuous a) (hA : HasCompactSupport a)
    (hb : Continuous b) (hB : HasCompactSupport b) : Continuous k ∧ HasCompactSupport k := by
  constructor
  · apply (q.proper.isClosedMap.isQuotientMap q.proper.continuous q.onto).continuous_iff.mpr
    have he : k ∘ q.hom = fun z => a z.1 * b z.2 := funext fun z => h z.1 z.2
    rw [he]
    exact (ha.comp continuous_fst).mul (hb.comp continuous_snd)
  · apply HasCompactSupport.intro ((hA.isCompact.prod hB.isCompact).image q.proper.continuous)
    intro z hz
    obtain ⟨⟨x,y⟩,rfl⟩ := q.onto z
    rw [h x y]
    by_contra hn
    obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp hn
    exact hz ⟨(x,y),⟨subset_tsupport _ hx,subset_tsupport _ hy⟩,rfl⟩
end KPArchRadial.ProductAssembly

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {C : KPTraceCoverData hζ 2 0} {he : Even n}
    (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
    (a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
    {f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension

variable (f) in
theorem kpJointFullLinearTest.factors :
    (linearAssembly K 2).Factors (kpJointFullLinearTest a f) (a ∘ jointCoordinates K) (finiteLinearTensor f) := by
  intro x y
  rfl

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

theorem kpJointFiniteData.cover_factors (h : kpJointFiniteData C f u) :
    (coverAssembly D C.levels C.proj).Factors (kpJointFullCoverTest T a u) (jointTransfer T a)
      (finiteCoverTensor D C.ε.val⁻¹ u) := by
  intro x y
  have he (v : NumberField.InfinitePlace K) : (x.val * y.val).right (.inr v) = x.val.right (.inr v) := by
    rw [← kpAdelicGLEval_kpNumberFieldAdelicProjection, map_mul, map_mul,
      ← ofFinite_finiteProjection D y, finiteCoord_infinite, mul_one,
      kpAdelicGLEval_kpNumberFieldAdelicProjection]
  rw [coverAssembly_apply, kpJointFullCoverTest, restrictedTensor_split D _ (h.weights T), jointTransfer]
  simp only [he, kpJointWeights]
  exact mul_right_comm _ _ _

variable {a} in
theorem kpJointFiniteUnits.full (ht : kpJointFiniteUnits C f u) (h : kpJointFiniteData C f u)
    (hs : kpJointFiniteSchwartz C f u) (ha : Continuous a) (hA : HasCompactSupport a) :
    (Continuous (kpJointFullLinearTest a f) ∧ HasCompactSupport (kpJointFullLinearTest a f)) ∧
    Continuous (kpJointFullCoverTest T a u) ∧ HasCompactSupport (kpJointFullCoverTest T a u) := by
  have := Global.adelicGL_t2Space K 2
  have := (adelicProjection_cover D C.levels C.proj).t2Space
  obtain ⟨⟨hl,hL⟩,hu,hU⟩ := ht.tensors h hs
  exact ⟨(kpJointFullLinearTest.factors a f).test (ha.comp (jointCoordinates K).continuous)
      (hA.comp_homeomorph (jointCoordinates K).toHomeomorph) hl.continuous hL,
    (h.cover_factors T a).test (continuous_jointTransfer T ha) (hasCompactSupport_jointTransfer T hA)
      hu.continuous hU⟩

end Langlands.KazhdanPatterson
