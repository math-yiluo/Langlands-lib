import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanMellinRemainder
import Langlands.Global.AdelicRadicalCharacterProof

/-! # Rational roots of Jordan masses -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Global Global.AdelicGroupPoints NumberField Filter
open scoped Classical CompactlySupported

section Fibres
variable {K : Type} [Field K] (n : ℕ) [NeZero n]
local notation "R" => Fin 2 → Kˣ
private local instance : Fintype (rootsOfUnity n K) := Fintype.ofFinite _

/-- All ordered diagonal roots of a scalar power, including the equal roots. -/
def scalarRootPairs (a : Kˣ) : Finset (Fin 2 → Kˣ) :=
  if h : ∃ x : Kˣ, x ^ n = a then
    Finset.univ.image fun z : Fin 2 → rootsOfUnity n K => fun i => (z i).val * h.choose
  else ∅

theorem mem_scalarRootPairs {t : R} {a : Kˣ} : t ∈ scalarRootPairs n a ↔ t ^ n = fun _ => a := by
  unfold scalarRootPairs
  split
  · next h =>
      rw [Finset.mem_image]
      constructor
      · rintro ⟨z,_,rfl⟩
        funext i
        rw [Pi.pow_apply,mul_pow,(mem_rootsOfUnity ..).mp (z i).property,one_mul,h.choose_spec]
      · intro he
        let z : Fin 2 → rootsOfUnity n K := fun i => ⟨t i / h.choose,(mem_rootsOfUnity ..).mpr (by
          rw [div_pow, h.choose_spec, div_eq_one]
          exact congrFun he i)⟩
        exact ⟨z,Finset.mem_univ _,funext fun i => div_mul_cancel _ _⟩
  · next h => exact iff_of_false (Finset.notMem_empty _) fun ht => h ⟨t 0,congrFun ht 0⟩

variable {n}
theorem card_scalarRootPairs (hζ : (primitiveRoots n K).Nonempty) {a : Kˣ}
    (h : ∃ x : Kˣ, x ^ n = a) : (scalarRootPairs n a).card = n ^ 2 := by
  have hi : Function.Injective (fun z : Fin 2 → rootsOfUnity n K => fun i => (z i).val * h.choose) := by
    intro z w he
    exact funext fun i => Subtype.ext (mul_right_cancel (congrFun he i))
  rw [scalarRootPairs,dite_eq_left h,Finset.card_image_of_injective _ hi,Finset.card_univ,
    Fintype.card_fun,Fintype.card_fin,← Nat.card_eq_fintype_card,
    ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).card_rootsOfUnity]

omit [NeZero n] in
theorem pair_constant_iff (t : R) : ¬Function.Injective t ↔ t = fun _ => t 0 := by
  constructor
  · intro h
    funext i
    fin_cases i
    · rfl
    by_contra hn
    apply h
    intro j k hjk
    fin_cases j <;> fin_cases k
    · rfl
    · exact (hn hjk.symm).elim
    · exact (hn hjk).elim
    · rfl
  · exact fun he hi => (by decide : (1 : Fin 2) ≠ 0) (hi (congrFun he 1))

/-- Pull back a scalar function to the ordered pairs whose powers collide. -/
def scalarRootTerm (n : ℕ) (f : Kˣ → ℂ) (t : Fin 2 → Kˣ) : ℂ :=
  if Function.Injective (t ^ n) then 0 else f (t 0 ^ n)

private theorem scalarRootTerm_sum (hζ : (primitiveRoots n K).Nonempty) (B : Finset Kˣ) (f : Kˣ → ℂ) :
    (∑ t ∈ B.biUnion (scalarRootPairs n), scalarRootTerm n f t) =
      (n : ℂ)^2 * ∑ a ∈ B with (∃ x : Kˣ, x ^ n = a), f a := by
  have hd : (B : Set Kˣ).PairwiseDisjoint (scalarRootPairs n) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro t ha hb
    exact hab (congrFun (((mem_scalarRootPairs n).mp ha).symm.trans ((mem_scalarRootPairs n).mp hb)) 0)
  rw [Finset.sum_biUnion hd, Finset.sum_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : ∃ x : Kˣ, x ^ n = a
  · have he (t) (ht : t ∈ scalarRootPairs n a) : scalarRootTerm n f t = f a := by
      have hx := (mem_scalarRootPairs n).mp ht
      have h0 : t 0 ^ n = a := congrFun hx 0
      have hn : ¬ Function.Injective (t ^ n) := by
        rw [hx]
        exact fun hi => (by decide : (0 : Fin 2) ≠ 1) (hi rfl)
      rw [scalarRootTerm, ite_eq_right hn, h0]
    rw [ite_eq_left h,Finset.sum_congr rfl he, Finset.sum_const, card_scalarRootPairs hζ h, nsmul_eq_mul]
    push_cast
    rfl
  · simp [scalarRootPairs,h]

theorem scalarRootTerm_hasSum (hζ : (primitiveRoots n K).Nonempty) (B : Finset Kˣ) (f : Kˣ → ℂ)
    (hf : ∀ x : Kˣ, x ^ n ∉ B → f (x ^ n) = 0) :
    HasSum (scalarRootTerm n f) ((n : ℂ)^2 * ∑ a ∈ B with (∃ x : Kˣ, x ^ n = a), f a) := by
  rw [← scalarRootTerm_sum hζ B f]
  apply hasSum_sum_of_ne_finset_zero
  intro t ht
  rw [scalarRootTerm]
  split
  · rfl
  · next h =>
      exact hf _ fun hm => ht (Finset.mem_biUnion.mpr
        ⟨_,hm,(mem_scalarRootPairs n).mpr ((pair_constant_iff _).mp h)⟩)

end Fibres

open private zero_mem_closure_units from
  Langlands.Global.AdelicRadicalCharacterProof

/-- The idèles are dense for the additive topology of the adèles. -/
theorem denseRange_idele_val (F : Type) [Field F] [NumberField F] :
    DenseRange (fun t : Ideles F => t.val) := by
  intro x
  have hd := (InfiniteAdeleRing.denseRange_algebraMap F).prodMap (denseRange_finiteAdeles_algebraMap F)
  refine hd.induction_on x isClosed_closure ?_
  rintro ⟨a,b⟩
  let g : Adeles F → Adeles F := fun y =>
    (if a = 0 then y.1 else algebraMap F _ a, if b = 0 then y.2 else algebraMap F _ b)
  have hg : Continuous g := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;>
      simp only [g,ha,hb,ite_true,ite_false] <;> fun_prop
  have h0 : Prod.map (algebraMap F (InfiniteAdeleRing F)) (algebraMap F (FiniteAdeles F)) (a,b) = g 0 := by
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [g,ha,hb]
  rw [h0]
  refine closure_minimal ?_ (isClosed_closure.preimage hg) (zero_mem_closure_units F)
  intro y hy
  apply subset_closure
  obtain ⟨hy₁,hy₂⟩ := Prod.isUnit_iff.mp (show IsUnit y from hy)
  have hu : IsUnit (g y) := by
    apply Prod.isUnit_iff.mpr
    constructor
    · change IsUnit (if a = 0 then y.1 else algebraMap F _ a)
      split
      · exact hy₁
      · next ha => exact (isUnit_iff_ne_zero.mpr ha).map _
    · change IsUnit (if b = 0 then y.2 else algebraMap F _ b)
      split
      · exact hy₂
      · next hb => exact (isUnit_iff_ne_zero.mpr hb).map _
  exact ⟨hu.unit,hu.unit_spec⟩

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula GeneralLinearGroupPoints
  Langlands.QuotientIntegration JacquetLanglands KTheory
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
local notation "E" => (D).cocycle.Extension
local notation "M" => E ⧸ kpSplitCentreLift D
local notation "hr" => Nat.succ_ne_zero 1
local notation "p" => kpSplitCentreQuotientProjection D hr
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K 2
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
local notation "hop" => kpSplitCentreQuotientProjection_isOpenQuotientMap D C.levels C.proj hr
open NormalizedTwoCocycle.Extension (inl projection)
local notation "S" => jordanSection K
local notation "H" => jordanCompact K
local notation "i" => inl (D).cocycle
local notation "ι" => (q).comp (i)
private local instance : T2Space N := (normOneAdelicHomeomorph K 2).symm.toHomeomorph.isEmbedding.t2Space

theorem ordinaryJordanTest_off (F : C_c(↥N, ℂ)) (a : Kˣ) (ha : a ∉ jordanIndices (ordinaryClasses K F)) :
    ordinaryJordanAdeleTest K F a = 0 := by
  apply ((denseRange_idele_val K).prodMap (denseRange_id (X := ↥H))).equalizer
    (ordinaryJordanAdeleTest_continuous_compact K F a).1 continuous_const
  funext ⟨t,k⟩
  change ordinaryJordanAdeleTest K F a (t.val,k) = 0
  rw [ordinaryJordanAdeleTest_idele]
  by_contra he
  exact ha (mem_jordanIndices.mpr ((finite_ordinaryClassSupport K F).mem_toFinset.mpr
    ⟨jordanElement a,rfl,(S t).val * k.val,he⟩))

theorem coverJordanTest_off (U : C_c(M, ℂ)) (hu : kpTraceAntiGenuine ι C.ε U)
    (x : Kˣ) (ha : x ^ n ∉ goodJordanIndices C U) :
    coverJordanAdeleTest C U (x ^ n) = 0 := by
  apply ((denseRange_idele_val K).prodMap (denseRange_id (X := ↥H))).equalizer
    (coverJordanAdeleTest_continuous_compact C U _).1 continuous_const
  funext ⟨t,k⟩
  change coverJordanAdeleTest C U (x ^ n) (t.val,k) = 0
  have he := coverJordanAdeleTest_idele C hu (x ^ n) t k
  rw [jordanIdeleTwist_power,one_mul] at he
  rw [← he]
  by_contra hn
  exact ha (Finset.mem_filter.mpr ⟨mem_jordanIndices.mpr ((finite_coverClassSupport C U).mem_toFinset.mpr
    ⟨jordanElement (x ^ n),rfl,Function.surjInv (hop).surjective ((S t).val * k.val),hn⟩),
    good_jordanElement_power C x⟩)

variable (Φ : (Adeles K × (↥(jordanCompact K)) → ℂ) → ℂ) (hΦ : Φ 0 = 0)
include hΦ

theorem ordinaryJordanRoot_hasSum (F : C_c(↥N, ℂ)) :
    HasSum (scalarRootTerm 1 (fun a => Φ (ordinaryJordanAdeleTest K F a)))
      (∑ a ∈ jordanIndices (ordinaryClasses K F), Φ (ordinaryJordanAdeleTest K F a)) := by
  have h1 : (primitiveRoots 1 K).Nonempty := by simp
  have h := scalarRootTerm_hasSum h1 (jordanIndices (ordinaryClasses K F))
    (fun a => Φ (ordinaryJordanAdeleTest K F a)) fun a ha => by
      rw [ordinaryJordanTest_off F (a ^ 1) ha,hΦ]
  simpa only [pow_one,Nat.cast_one,one_pow,one_mul,exists_eq,Finset.filter_true] using h

theorem coverJordanRoot_hasSum (U : C_c(M, ℂ)) (hu : kpTraceAntiGenuine ι C.ε U) :
    HasSum (scalarRootTerm n (fun a => Φ (coverJordanAdeleTest C U a)))
      ((n : ℂ)^2 * ∑ a ∈ goodJordanIndices C U with (∃ x : Kˣ, x ^ n = a), Φ (coverJordanAdeleTest C U a)) := by
  apply scalarRootTerm_hasSum hζ
  intro x hx
  rw [coverJordanTest_off C U hu x hx,hΦ]

end Langlands.KazhdanPatterson.RankTwoMoments
