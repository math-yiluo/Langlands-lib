import Langlands.Covering.KazhdanPatterson.KPJointRestrictedOrbit
import Langlands.Covering.KazhdanPatterson.KPArchJointTransfer

/-! # Adelic tests from joint archimedean transfer and finite factors -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open BaseChange JacquetLanglands TraceFormula Global Filter KTheory KPArchRadial AdelicBlockDeterminantCharacter
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical NNReal
attribute [local instance] trivialCoefficientAction

private theorem finprod_places {α β : Type} [Fintype β] (b : α ⊕ β → ℂ)
    (hb : Function.HasFiniteMulSupport b) :
    (∏ᶠ i, b i) = (∏ᶠ v, b (.inl v)) * ∏ v, b (.inr v) := by
  have hd : Disjoint (Set.range (Sum.inl : α → α ⊕ β)) (Set.range Sum.inr) := by
    rw [Set.disjoint_left]
    rintro _ ⟨v,rfl⟩ ⟨w,h⟩
    cases h
  have h := finprod_mem_union' (f := b) hd (hb.inter_of_right _) (hb.inter_of_right _)
  rwa [Set.range_inl_union_range_inr, finprod_mem_univ, finprod_mem_range Sum.inl_injective,
    finprod_mem_range Sum.inr_injective, finprod_eq_prod_of_fintype (fun v => b (.inr v))] at h

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "V" => KTheory.NumberFieldPlace K
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "L" => fun w => GeneralLinear 2 (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "p" => kpNumberFieldAdelicProjection D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (by decide : (2 : ℕ) ≠ 0)
  (fun b => Subtype.ext b.property)
local notation "B" => fun w => (C.datum.localCocycle w).Extension
local notation "J" => fun w => GeneralLinearGroup.integralSubgroup (Fin 2) (kpNumberFieldIntegralRings w)

/-- Finite local matching, coefficient covariance, and normalization on units. -/
def kpJointFiniteData (C : KPTraceCoverData hζ 2 c)
    (f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ) : Prop :=
  (∀ v, kpTraceFiniteMatch C v (f v) (u v)) ∧
  (∀ v b g, u v (inl (C.datum.localCocycle (.inl v)) b * g) = (C.ε.val⁻¹ b : ℂ) * u v g) ∧
  ∀ᶠ v : FinitePlace K in cofinite,
    (∀ g : (L) (.inl v), kpTraceUnitDetAt (.inl v) g →
      f v g = if g ∈ (J) (.inl v) then 1 else 0) ∧
    (∀ g : (C.datum.localCocycle (.inl v)).Extension, kpTraceUnitDetAt (.inl v) g.right →
      u v g = kpTraceTailUnit C.datum C.ε.val (.inl v) g)

variable (T : ∀ v : NumberField.InfinitePlace K, MatchingOperator v C he)
  (a : (∀ v : NumberField.InfinitePlace K, GeneralLinear 2 (placeCompletion K (.inr v))) → ℂ)
  (f : ∀ v : FinitePlace K, GeneralLinear 2 (placeCompletion K (.inl v)) → ℂ)
  (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)

/-- Ordinary product evaluated directly in norm-one coordinates. -/
def kpJointLinearTest (g : H) : ℂ :=
  a (fun v => kpAdelicGLEval 2 (.inr v) g.val) * ∏ᶠ v, f v (kpAdelicGLEval 2 (.inl v) g.val)

/-- The scalar factors of the covering test, including the local weights at infinity. -/
def kpJointWeights : ∀ w : V, (B) w → ℂ
  | .inl v => u v
  | .inr v => (T v).weight

/-- On the full cover evaluate the joint function once on the tuple of substituted points. -/
def kpJointFullCoverTest (g : E) : ℂ :=
  (D).restrictedTensor (kpJointWeights T u) g * a (fun v => (T v).point (g.right (.inr v)))

/-- Restriction to norm one via the splitting of the covering group. -/
def kpJointCoverTest (g : M) : ℂ :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  kpJointFullCoverTest T a u ((d).symm (1,g))

variable {f u}

theorem kpJointFiniteData.weights (h : kpJointFiniteData C f u) :
    (D).IsGenuineLocalFactors C.ε.val⁻¹ (kpJointWeights T u) := by
  constructor
  · rintro (v|v)
    · exact h.2.1 v
    · exact (T v).anti
  · have hall : ∀ᶠ w : V in cofinite, ∀ v, w = Sum.inl v →
        ∀ g : (B) (.inl v), kpTraceUnitDetAt (.inl v) g.right →
          u v g = kpTraceTailUnit D C.ε.val (.inl v) g := by
      apply eventually_cofinite.mpr
      apply ((eventually_cofinite.mp h.2.2).image (Sum.inl : FinitePlace K → V)).subset
      intro w hw
      by_contra hn
      apply hw
      rintro v rfl
      by_contra hbad
      exact hn ⟨v,fun ht => hbad ht.2,rfl⟩
    have hfin : ∀ᶠ w : V in cofinite, w ∉ Set.range (Sum.inr : I → V) :=
      (Set.finite_range _).eventually_cofinite_notMem
    filter_upwards [hall, hfin, eventually_adelicTameLinearLevel_eq (K := K) n 2] with w hw hv hl g hg
    obtain ⟨hleft,hright⟩ := ((D).mem_liftedLevel_iff w g).mp hg
    rw [hl] at hright
    cases w with
    | inr v => exact (hv ⟨v,rfl⟩).elim
    | inl v =>
      change u v g = 1
      rw [hw v rfl g (determinant_mem_unitSubgroup _ hright), kpTraceTailUnit, ite_eq_left hright,
        hleft, map_one, inv_one, Units.val_one]

theorem kpJointFiniteData.fullCoverTest (h : kpJointFiniteData C f u) (g : (D).RestrictedLocalCovers) :
    kpJointFullCoverTest T a u ((D).coverMap g) =
      jointTransfer T a (kpArchAssembly D (fun v => g (.inr v))) * ∏ᶠ v, u v (g (.inl v)) := by
  have hw := h.weights T
  rw [kpJointFullCoverTest, hw.restrictedTensor_coverMap, finprod_places _ (hw.hasFiniteMulSupport g),
    jointTransfer_assembly]
  exact mul_rotate _ _ _

theorem kpJointFiniteData.antiGenuine (h : kpJointFiniteData C f u) :
    kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε (kpJointCoverTest T a u) := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro b g
  have hb : (d).symm (1, q (inl (D).cocycle b)) = inl (D).cocycle b := by
    apply (d).injective
    rw [(d).apply_symm_apply, kpTraceCoverSplit_apply, kpNumberFieldAdelicProjection_inl, map_one]
  change kpJointFullCoverTest T a u ((d).symm (1, q (inl (D).cocycle b) * g)) =
    (C.ε.val⁻¹ b : ℂ) * kpJointFullCoverTest T a u ((d).symm (1,g))
  rw [show ((1, q (inl (D).cocycle b) * g) : ℝ≥0ˣ × M) = (1,q (inl (D).cocycle b)) * (1,g)
    from Prod.ext (one_mul _).symm rfl, map_mul, hb, kpJointFullCoverTest, kpJointFullCoverTest,
    (h.weights T).restrictedTensor_inl_mul, mul_assoc]
  simp

theorem kpJointFiniteData.pair (h : kpJointFiniteData C f u) :
    kpJointFactoredPair D (by decide : (2 : ℕ) ≠ 0) C.ε.val a (jointTransfer T a ∘ kpArchAssembly D)
      f u (kpJointLinearTest a f) (kpJointCoverTest T a u) := by
  refine ⟨?_,?_,h.2.2⟩
  · intro g hg
    let y : H := ⟨g,hg⟩
    have he : (kpTraceNormSplit (by decide : (2 : ℕ) ≠ 0)).symm g = (1,y) := by
      rw [← show kpTraceNormSplit (by decide : (2 : ℕ) ≠ 0) (1,y) = g from kpTraceNormSplit_one _ y,
        ContinuousMulEquiv.symm_apply_apply]
    rw [he]
    rfl
  · let := C.topology
    let := C.group
    let := (D).adelicTopology
    intro g hg
    change determinantNorm K 2 (p ((D).coverMap g)) = 1 at hg
    have he : d ((D).coverMap g) = (1, q ((D).coverMap g)) := by rw [kpTraceCoverSplit_apply, hg]
    change kpJointFullCoverTest T a u ((d).symm (1, q ((D).coverMap g))) = _
    rw [← he, ContinuousMulEquiv.symm_apply_apply]
    exact h.fullCoverTest T a g

end Langlands.KazhdanPatterson
