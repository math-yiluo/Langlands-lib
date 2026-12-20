import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitPairClasses
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralGeometry

noncomputable section
open Set
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.TraceFormula Langlands.JacquetLanglands
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits diagonalMatrixUnits_val)
variable {F : Type} [Field F]
local notation "P" => RegularSplitPair F
local notation "D" => ConjClasses (RationalGL F 2)
local notation "δ" => diagonalMatrixUnits (n := Fin 2) F

variable (n : ℕ)

/-- The power class of the diagonal matrix associated to a pair. -/
def splitPowerClass (s : P) : D := ConjClasses.mk (δ s.val ^ n)

/-- Split power classes with distinct powered eigenvalues. -/
def IsRegularSplitPower (c : D) : Prop :=
  ∃ s : P, Function.Injective (s.val ^ n) ∧ splitPowerClass n s = c

theorem regular_splitPower_iff (s : P) :
    IsRegularSemisimple (δ s.val ^ n) ↔ Function.Injective (s.val ^ n) := by
  rw [← map_pow, show δ (s.val ^ n) = Langlands.GeneralLinear.Iwasawa.diagonalUnits (s.val ^ n)
    from Units.ext rfl, kp_isRegularSemisimple_diagonalUnits_iff]

variable {n}

theorem splitPowerClass_eq_iff {s t : P} (hs : Function.Injective (s.val ^ n))
    (ht : Function.Injective (t.val ^ n)) :
    splitPowerClass n s = splitPowerClass n t ↔
      s.val ^ n = t.val ^ n ∨ s.val ^ n = (splitPairReverse t).val ^ n := by
  unfold splitPowerClass
  rw [← map_pow, ← map_pow]
  exact (splitPairClass_eq_iff ⟨_,hs⟩ ⟨_,ht⟩).trans (or_congr Subtype.ext_iff Subtype.ext_iff)

private theorem injective_of_pow {s : Fin 2 → Fˣ} (hs : Function.Injective (s ^ n)) :
    Function.Injective s := fun i j h => hs (by simp only [Pi.pow_apply, h])

private theorem reverse_pow {s : P} (hs : Function.Injective (s.val ^ n)) :
    Function.Injective ((splitPairReverse s).val ^ n) :=
  hs.comp Fin.revPerm.injective

section Roots
variable [NeZero n]
local notation "A" => Fin 2 → rootsOfUnity n F

private def twistPair {s : P} (hs : Function.Injective (s.val ^ n)) (z : A) : P :=
  ⟨fun i => (z i).val * s.val i, injective_of_pow (n := n) (by
    convert hs using 1
    funext i
    rw [Pi.pow_apply, Pi.pow_apply, mul_pow, (mem_rootsOfUnity ..).mp (z i).property, one_mul])⟩

private local instance : Fintype (rootsOfUnity n F) := Fintype.ofFinite _

private def orderedRoots {s : P} (hs : Function.Injective (s.val ^ n)) : Finset P :=
  Finset.univ.image (twistPair hs)

private theorem mem_orderedRoots {s t : P} (hs : Function.Injective (s.val ^ n)) :
    t ∈ orderedRoots hs ↔ t.val ^ n = s.val ^ n := by
  rw [orderedRoots, Finset.mem_image]
  constructor
  · rintro ⟨z,_,rfl⟩
    funext i
    simp only [twistPair, Pi.pow_apply, mul_pow, (mem_rootsOfUnity ..).mp (z i).property, one_mul]
  · intro he
    let z : A := fun i => ⟨t.val i / s.val i, (mem_rootsOfUnity ..).mpr (by
      rw [div_pow, div_eq_one]
      exact congrFun he i)⟩
    exact ⟨z,Finset.mem_univ _,Subtype.ext (funext fun i => div_mul_cancel _ _)⟩

private theorem card_orderedRoots (hζ : (primitiveRoots n F).Nonempty)
    {s : P} (hs : Function.Injective (s.val ^ n)) : (orderedRoots hs).card = n ^ 2 := by
  have hi : Function.Injective (twistPair hs) := by
    intro z w h
    funext i
    exact Subtype.ext (mul_right_cancel (b := s.val i) (congrFun (congrArg Subtype.val h) i))
  rw [orderedRoots, Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ← Nat.card_eq_fintype_card, ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec).card_rootsOfUnity]

variable (n) in
/-- Both orderings of the roots of a regular split power class. All other
classes have empty fibre by convention. -/
def splitPowerFibre (c : D) : Finset P :=
  if h : IsRegularSplitPower n c then
    orderedRoots h.choose_spec.1 ∪ orderedRoots (reverse_pow h.choose_spec.1)
  else ∅

theorem mem_splitPowerFibre {s : P} {c : D} :
    s ∈ splitPowerFibre n c ↔ Function.Injective (s.val ^ n) ∧ splitPowerClass n s = c := by
  unfold splitPowerFibre
  split
  next h =>
    have ht := h.choose_spec.1
    rw [Finset.mem_union, mem_orderedRoots, mem_orderedRoots]
    constructor
    · intro hp
      have hi : Function.Injective (s.val ^ n) := hp.elim (fun e => e.symm ▸ ht)
        (fun e => e.symm ▸ reverse_pow ht)
      exact ⟨hi, ((splitPowerClass_eq_iff hi ht).mpr hp).trans h.choose_spec.2⟩
    · rintro ⟨hi,he⟩
      exact (splitPowerClass_eq_iff hi ht).mp (he.trans h.choose_spec.2.symm)
  next h => exact iff_of_false (Finset.notMem_empty _) (fun hs => h ⟨s,hs⟩)

theorem card_splitPowerFibre (hζ : (primitiveRoots n F).Nonempty) {c : D}
    (hc : IsRegularSplitPower n c) : (splitPowerFibre n c).card = 2 * n ^ 2 := by
  let s := hc.choose
  have hs : Function.Injective (s.val ^ n) := hc.choose_spec.1
  have hd : Disjoint (orderedRoots hs) (orderedRoots (reverse_pow hs)) := by
    refine Finset.disjoint_left.mpr fun t ht ht' => ?_
    have he := ((mem_orderedRoots hs).mp ht).symm.trans ((mem_orderedRoots _).mp ht')
    exact (by decide : (0 : Fin 2) ≠ 1) (hs (congrFun he 0))
  rw [splitPowerFibre, dite_eq_left hc, Finset.card_union_of_disjoint hd,
    card_orderedRoots hζ, card_orderedRoots hζ, two_mul]

variable (n) in
/-- The ordered preimages with regular power above a finite set of classes. -/
def splitPowerPairsOver (S : Finset D) : Finset P := S.biUnion (splitPowerFibre n)

theorem mem_splitPowerPairsOver {s : P} {S : Finset D} :
    s ∈ splitPowerPairsOver n S ↔ Function.Injective (s.val ^ n) ∧ splitPowerClass n s ∈ S := by
  simp only [splitPowerPairsOver, Finset.mem_biUnion, mem_splitPowerFibre]
  exact ⟨fun ⟨_,h,hi,he⟩ => ⟨hi,he.symm ▸ h⟩,fun ⟨hi,h⟩ => ⟨_,h,hi,rfl⟩⟩

theorem sum_splitPowerPairsOver (hζ : (primitiveRoots n F).Nonempty) (S : Finset D) (f : D → ℂ) :
    (∑ s ∈ splitPowerPairsOver n S, f (splitPowerClass n s)) =
      2 * (n : ℂ) ^ 2 * ∑ c ∈ S with IsRegularSplitPower n c, f c := by
  have hd : Set.PairwiseDisjoint (↑S : Set D) (splitPowerFibre n) := by
    intro c _ d _ h
    exact Finset.disjoint_left.mpr fun _ hc hd => h (((mem_splitPowerFibre.mp hc).2.symm).trans
      (mem_splitPowerFibre.mp hd).2)
  rw [splitPowerPairsOver, Finset.sum_biUnion hd, Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : IsRegularSplitPower n c
  · rw [ite_eq_left hc, Finset.sum_congr (s₁ := splitPowerFibre n c) rfl
      (fun s hs => congrArg f (mem_splitPowerFibre.mp hs).2), Finset.sum_const,
      card_splitPowerFibre hζ hc, nsmul_eq_mul]
    push_cast
    rfl
  · rw [ite_eq_right hc, splitPowerFibre, dite_eq_right hc, Finset.sum_empty, mul_zero]

end Roots
end Langlands.KazhdanPatterson.RankTwoMoments
