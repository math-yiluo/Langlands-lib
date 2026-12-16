import Langlands.Covering.KazhdanPatterson.KPArchAdelicTensors
import Langlands.Covering.KazhdanPatterson.KPTraceAdelicTensor
import Langlands.TraceFormula.CompactSmoothAdelicGLTestConvolution

/-! # Support and evaluation of the finite adelic tensors -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
open scoped Classical RestrictedProduct
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Filter Set
open NormalizedTwoCocycle.Extension (projection sectionMap)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => Global.FinitePlace K
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r

theorem finiteCoord_infinite (b : FiniteAdelicGL K r) (v : I) :
    kpAdelicGLEval r (.inr v) (AdelicGL.ofFinite K r b) = 1 := by
  rw [← map_one (kpAdelicGLEval r (.inr v))]
  apply Units.ext
  ext i j
  change AdelicGL.infinite K r (AdelicGL.ofFinite K r b) i j v = AdelicGL.infinite K r 1 i j v
  rw [AdelicGL.infinite_ofFinite, map_one]

private theorem compact_by_projection {Y : Type} [TopologicalSpace Y] [T2Space Y]
    (p : Y → FiniteAdelicGL K r) (hp : IsProperMap p) (k : Y → ℂ)
    {G : V → Type} [∀ w, TopologicalSpace (G w)] (a : ∀ w, G w → (L) w)
    (ha : ∀ w, Continuous (a w)) (u : ∀ w, G w → ℂ) (hk : ∀ w, HasCompactSupport (u w))
    (ht : ∀ᶠ w in cofinite, ∀ x, u w x ≠ 0 → a w x ∈ J w)
    (hs : ∀ b, k b ≠ 0 → ∀ v : W, ∃ x, u (.inl v) x ≠ 0 ∧
      a (.inl v) x = kpAdelicGLEval r (.inl v) (AdelicGL.ofFinite K r (p b))) :
    HasCompactSupport k := by
  let P (w : V) := IsCompact (J w : Set ((L) w)) ∧ ∀ x, u w x ≠ 0 → a w x ∈ J w
  let S (w : V) := if P w then (J w : Set ((L) w)) else insert 1 (a w '' tsupport (u w))
  have hc (w : V) : IsCompact (S w) := by
    unfold S
    split
    · exact ‹P w›.1
    · exact ((hk w).isCompact.image (ha w)).insert 1
  have hl : ∀ᶠ w in cofinite, S w ⊆ (J w : Set ((L) w)) := by
    filter_upwards [kpTrace_compact_open_levels (K := K) n r, ht] with w h h'
    rw [show S w = _ from ite_eq_left (show P w from ⟨h.1,h'⟩)]
  have hb := (kpTraceRestrictedTest.compact_box S hc hl).image
    ((AdelicGL.finite K r).continuous.comp (Q).continuous)
  apply HasCompactSupport.intro (hp.isCompact_preimage hb)
  intro b h
  by_contra hn
  apply h
  refine ⟨(Q).symm (AdelicGL.ofFinite K r (p b)), ?_, ?_⟩
  · intro w
    rw [kpNumberFieldAdelicLinearHomeomorph_symm_apply]
    rcases w with v|v
    · obtain ⟨x,hx,he⟩ := hs b hn v
      rw [← he]
      unfold S
      split
      · exact (show P (.inl v) from by assumption).2 x hx
      · exact mem_insert_of_mem _ ⟨x,subset_tsupport _ hx,rfl⟩
    · rw [finiteCoord_infinite]
      unfold S
      split
      · exact (J _).one_mem
      · exact mem_insert _ _
  · change AdelicGL.finite K r ((Q) ((Q).symm (AdelicGL.ofFinite K r (p b)))) = _
    rw [ContinuousMulEquiv.apply_symm_apply, AdelicGL.finite_ofFinite]

theorem finiteLinearTensor_compact (f : ∀ w : V, (L) w → ℂ)
    (hk : ∀ w, HasCompactSupport (f w))
    (ht : ∀ᶠ w in cofinite, ∀ x, f w x = if x ∈ J w then 1 else 0) :
    HasCompactSupport (finiteLinearTensor (fun v : W => f (.inl v))) := by
  have := TraceFormula.finiteAdelicGL_t2Space K r
  apply compact_by_projection (n := n) (r := r) id isProperMap_id _
    (fun _ => id) (fun _ => continuous_id) f hk
  · filter_upwards [ht] with w h x hx
    exact by_contra fun hn => hx ((h x).trans (ite_eq_right hn))
  intro b hb v
  let z := (Q).symm (AdelicGL.ofFinite K r b)
  have hz : ∀ᶠ w in cofinite, f w (z w) = 1 := by
    filter_upwards [ht,z.eventually] with w h hi
    exact (h _).trans (ite_eq_left hi)
  have hm : Function.HasFiniteMulSupport (fun v : W => f (.inl v) (z (.inl v))) :=
    eventually_cofinite.mp (Sum.inl_injective.tendsto_cofinite.eventually hz)
  refine ⟨z (.inl v), fun h => hb (finprod_eq_zero _ v h hm), rfl⟩

variable {A : Type} [CommGroup A] (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "E" => fun w => (D.localCocycle w).Extension
local notation "B" => kpFiniteAdelicCover D

/-- Give the finite tests auxiliary factors with value one at the infinite identities. -/
def finiteCoverExtension (ε : A →* ℂˣ) (u : ∀ v : W, (E) (.inl v) → ℂ) :
    ∀ w : V, (E) w → ℂ
  | .inl v => u v
  | .inr v => kpTraceTailUnit D ε (.inr v)

variable {ε : A →* ℂˣ} {u : ∀ w : KTheory.NumberFieldPlace K, (D.localCocycle w).Extension → ℂ}

omit [NeZero n] in
theorem finiteCoverExtension_genuine (hu : D.IsGenuineLocalFactors ε⁻¹ u) :
    D.IsGenuineLocalFactors ε⁻¹ (finiteCoverExtension D ε fun v => u (.inl v)) := by
  constructor
  · rintro (v|v)
    · exact hu.genuine _
    · exact kpTraceTailUnit_genuine D ε _
  · have hi : ∀ᶠ w : V in cofinite, w ∉ Set.range (Sum.inr : I → V) :=
      (Set.finite_range _).compl_mem_cofinite
    filter_upwards [hu.eventually_eq_one,hi] with w h hn
    rcases w with v|v
    · exact h
    · exact (hn ⟨v,rfl⟩).elim

theorem finiteCoverExtension_eval (hu : D.IsGenuineLocalFactors ε⁻¹ u) (b : B) :
    D.restrictedTensor (finiteCoverExtension D ε fun v => u (.inl v)) b.val =
      finiteCoverTensor D ε⁻¹ (fun v => u (.inl v)) b := by
  have h := restrictedTensor_split D _ (finiteCoverExtension_genuine D hu) 1 b
  have h1 : kpArchTensor D ε⁻¹ (fun v => kpTraceTailUnit D ε (.inr v)) 1 = 1 := by
    change (ε⁻¹ 1 : ℂ) * (∏ v : I, kpTraceTailUnit D ε (.inr v) 1) = 1
    rw [map_one, Units.val_one, one_mul]
    apply Finset.prod_eq_one
    intro v _
    unfold kpTraceTailUnit
    change (if (1 : (L) (.inr v)) ∈ GeneralLinearGroup.integralSubgroup (Fin r)
      (kpNumberFieldIntegralRings (.inr v)) then (((ε 1)⁻¹ : ℂˣ) : ℂ) else 0) = 1
    rw [ite_eq_left (Subgroup.one_mem _),map_one,inv_one,Units.val_one]
  rw [Subgroup.coe_one,one_mul] at h
  exact h.trans (congrArg (· * _) h1 |>.trans (one_mul _))

variable [Finite A] [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (ho : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hp : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include ho hp in
theorem finiteCoverTensor_compact {χ : A →* ℂˣ} (hu : D.IsGenuineLocalFactors χ u)
    (hk : ∀ w, HasCompactSupport (u w)) (ht : ∀ᶠ w in cofinite, ∀ x, u w x ≠ 0 → x.right ∈ J w) :
    letI := D.adelicTopology
    HasCompactSupport (finiteCoverTensor D χ (fun v => u (.inl v))) := by
  let := D.adelicTopology
  have := D.adelic_isTopologicalGroup ho
  have := TraceFormula.finiteAdelicGL_t2Space K r
  have hf := finiteProjection_cover D ho hp
  have := hf.t2Space
  apply compact_by_projection (finiteProjection D) hf.isProperMap _
    (fun w => projection (D.localCocycle w)) (fun w => (hp w).continuous) u hk ht
  intro b hb v
  let x (w : V) := sectionMap (D.localCocycle w) (b.val.right w)
  have hx : ∀ᶠ w in cofinite, u w (x w) = 1 := by
    filter_upwards [hu.eventually_eq_one,b.val.right.eventually] with w h hw
    exact h _ ((D.mem_liftedLevel_iff w _).mpr ⟨rfl,hw⟩)
  have hm : Function.HasFiniteMulSupport (fun v : W => u (.inl v) (x (.inl v))) :=
    eventually_cofinite.mp (Sum.inl_injective.tendsto_cofinite.eventually hx)
  refine ⟨x (.inl v),fun h => hb ?_,?_⟩
  · exact mul_eq_zero_of_right _ (finprod_eq_zero _ v h hm)
  · rw [ofFinite_finiteProjection,kpAdelicGLEval_kpNumberFieldAdelicProjection]
    rfl

end Langlands.KazhdanPatterson.KPArchRadial
