import Langlands.Covering.KazhdanPatterson.KPJointLinearCoordinates
import Langlands.Covering.KazhdanPatterson.KPJointFiniteSupport
import Langlands.Covering.KazhdanPatterson.KPArchFiniteSupport

/-! # Pullback of finite adelic tests in product coordinates -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open Global KTheory KPArchRadial Filter
open NumberField hiding FinitePlace InfinitePlace
open GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open NormalizedTwoCocycle.Extension (sectionMap inl)
open scoped Classical RestrictedProduct
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- The two pointwise requirements for applying product integration to a tensor. -/
def kpJointTensorPullback {U Y S : Type} [Fintype S] {G : S → Type}
    (q : U × (∀ i, G i) → Y) (k : Y → ℂ) (f : ∀ i, G i → ℂ) : Prop :=
  (∀ y, k y ≠ 0 → y ∈ Set.range q) ∧ ∀ u g, k (q (u,g)) = ∏ i, f i (g i)

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0) (V : Finset (FinitePlace K))
local notation "W" => {v : FinitePlace K // v ∉ V}
local notation "I" => KTheory.NumberFieldPlace K
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2
local notation "L" => fun v : FinitePlace K => GeneralLinear 2 (HeightOneSpectrum.adicAbv K v).Completion
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n 2
local notation "ι" => AdelicGL.ofFinite K 2
local notation "e" => fun v : V => MulEquiv.refl (L v.val)
local notation "q" => kpJointCoordinates J V e

omit [NeZero n] in
private theorem linear_unit (w : W) (hw : (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n)
    (f : ∀ v : V, L v.val → ℂ) (x : L w.val) :
    kpJointFiniteLinear V f w.val x = if x ∈ J (.inl w.val) then 1 else 0 := by
  rw [kpJointFiniteLinear,dite_eq_right w.property,kpTraceLinearTailUnit,adelicTameLinearLevel,ite_eq_left hw]

theorem kpJointTensorPullback.linear (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n)
    (f : ∀ v : V, L v.val → ℂ) :
    kpJointTensorPullback (kpJointLinearMap n V) (finiteLinearTensor (kpJointFiniteLinear V f)) f := by
  constructor
  · intro b hb
    apply (kpJointLinearMap_range n V b).mpr
    let x := (Q).symm (ι b)
    let d (i : FinitePlace K) := kpJointFiniteLinear V f i (x (.inl i))
    have hd : Function.HasFiniteMulSupport d := by
      apply eventually_cofinite.mp
      filter_upwards [Sum.inl_injective.tendsto_cofinite.eventually x.eventually,
        V.finite_toSet.eventually_cofinite_notMem] with i hi hn
      exact (linear_unit V ⟨i,hn⟩ (hv _) f _).trans (ite_eq_left hi)
    intro w
    by_contra hn
    exact hb (finprod_eq_zero d w.val ((linear_unit V w (hv w) f _).trans (ite_eq_right hn)) hd)
  · intro u g
    rw [finiteLinearTensor,kpJointLinearMap_ofFinite]
    simp_rw [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := V), ← Finset.prod_attach V,
      show V.attach = (Finset.univ : Finset V) by ext; simp]
    · apply Finset.prod_congr rfl
      intro v _
      rw [kpJointCoordinates.inside _ _ _ _ v,kpJointFiniteLinear,dite_eq_left v.property]
      rfl
    · intro i hi
      by_contra hn
      apply hi
      let w : W := ⟨i,hn⟩
      exact (linear_unit V w (hv w) f _).trans (ite_eq_left (by
        rw [kpJointCoordinates.outside _ _ _ _ w]
        exact (u w).property))

local notation "D" => C.datum
local notation "j" => fun v : V => C.traceLocalEquiv v.val
local notation "p" => kpJointCoordinates (D).liftedLevel V j
local notation "F" => finiteCoverExtension D C.ε.val
variable (t : ∀ v : V, (kpFinitePlaceTwistedCocycle hζ v.val 0 C.hc C.ρ).Extension → ℂ)
local notation "T" => kpJointFiniteCover C V t

private theorem cover_factors (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n)
    (ht : ∀ (i : FinitePlace K) (b : rootsOfUnity n K) (x : ((D).localCocycle (.inl i)).Extension),
      T i (inl ((D).localCocycle (.inl i)) b * x) = (C.ε.val⁻¹ b : ℂ) * T i x) :
    (D).IsGenuineLocalFactors C.ε.val⁻¹ (F T) := by
  constructor
  · rintro (i|i)
    · exact ht i
    · exact kpTraceTailUnit_genuine D C.ε.val _
  · have h₁ : ∀ᶠ w : I in cofinite, w ∉ Set.range (Sum.inr : NumberField.InfinitePlace K → I) :=
      (Set.finite_range _).compl_mem_cofinite
    filter_upwards [h₁,(V.finite_toSet.image (Sum.inl : FinitePlace K → I)).compl_mem_cofinite] with w h hn
    rcases w with i|i
    · have hi : i ∉ V := fun hi => hn ⟨i,hi,rfl⟩
      change ∀ x ∈ (D).liftedLevel (.inl i), T i x = 1
      rw [kpJointFiniteCover,dite_eq_right hi]
      exact kpTraceTailUnit_on_level D C.ε.val _ (hv ⟨i,hi⟩)
    · exact (h ⟨i,rfl⟩).elim

theorem kpJointTensorPullback.cover (hV : V.Nonempty)
    (hv : ∀ w : W, (Sum.inl w.val : I) ∈ kpNumberFieldTamePlaces (K := K) n)
    (ht : ∀ (i : FinitePlace K) (b : rootsOfUnity n K) (x : ((D).localCocycle (.inl i)).Extension),
      T i (inl ((D).localCocycle (.inl i)) b * x) = (C.ε.val⁻¹ b : ℂ) * T i x) :
    kpJointTensorPullback (C.jointCoverMap V) (finiteCoverTensor D C.ε.val⁻¹ T) t := by
  have hf := cover_factors C V t hv ht
  constructor
  · intro b hb
    apply (C.jointCoverMap_range V hV b).mpr
    let x (i : I) := sectionMap ((D).localCocycle i) (b.val.right i)
    have hx : ∀ᶠ i in cofinite, F T i (x i) = 1 := by
      filter_upwards [hf.eventually_eq_one,b.val.right.eventually] with i hi h
      exact hi _ (((D).mem_liftedLevel_iff i _).mpr ⟨rfl,h⟩)
    have hm : Function.HasFiniteMulSupport (fun i : FinitePlace K => T i (x (.inl i))) :=
      eventually_cofinite.mp (Sum.inl_injective.tendsto_cofinite.eventually hx)
    intro w
    by_contra hn
    apply hb
    refine mul_eq_zero_of_right _ (finprod_eq_zero _ w.val ?_ hm)
    rw [kpJointFiniteCover,dite_eq_right w.property,kpTraceTailUnit]
    rw [adelicTameLinearLevel,ite_eq_left (hv w)] at hn
    exact ite_eq_right hn
  · intro u g
    have he : (D).restrictedTensor (F T) (C.jointCoverMap V (u,g)).val =
        finiteCoverTensor D C.ε.val⁻¹ T (C.jointCoverMap V (u,g)) := finiteCoverExtension_eval D hf _
    rw [← he,C.jointCoverMap_val,hf.restrictedTensor_coverMap,
      finprod_eq_prod_of_mulSupport_subset _ (s := V.map Function.Embedding.inl),Finset.prod_map,
      ← Finset.prod_attach V, show V.attach = (Finset.univ : Finset V) by ext; simp]
    · apply Finset.prod_congr rfl
      intro v _
      change T v.val (p (u,g) (.inl v.val)) = _
      rw [kpJointCoordinates.inside _ _ _ _ v,kpJointFiniteCover,dite_eq_left v.property]
      exact congrArg (t v) ((C.traceLocalEquiv v.val).symm_apply_apply (g v))
    · rintro (i|i) hi
      · by_contra hn
        have h : i ∉ V := fun h => hn (Finset.mem_map.mpr ⟨i,h,rfl⟩)
        apply hi
        change T i (p (u,g) (.inl i)) = 1
        rw [kpJointFiniteCover,dite_eq_right h,kpJointCoordinates.outside _ _ _ _ ⟨i,h⟩]
        exact kpTraceTailUnit_on_level D C.ε.val _ (hv ⟨i,h⟩) _ (u ⟨i,h⟩).property
      · exfalso
        apply hi
        change kpTraceTailUnit D C.ε.val (.inr i) 1 = 1
        unfold kpTraceTailUnit
        change (if (1 : GeneralLinear 2 (placeCompletion K (.inr i))) ∈ GeneralLinearGroup.integralSubgroup
          (Fin 2) (kpNumberFieldIntegralRings (.inr i)) then (((C.ε.val 1)⁻¹ : ℂˣ) : ℂ) else 0) = 1
        rw [ite_eq_left (Subgroup.one_mem _),map_one,inv_one,Units.val_one]

end Langlands.KazhdanPatterson
