import Langlands.Algebra.EnvelopingFixedWeightDecomposition
import Langlands.Algebra.RankOneMatrixRootBasis
import Mathlib.Tactic.NoncommRing

/-! # Balanced monomials in the positive Witt enveloping algebra -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Algebra.RankOneMatrix

open UniversalEnvelopingAlgebra
open Langlands.Algebra.UniversalEnveloping

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem paired_power_mem {A : Type*} [Ring A] [Algebra ℂ A]
    (B : Subalgebra ℂ A) {x y z : A} (hz : z ∈ B) (hxy : x * y ∈ B)
    (hxz : Commute x z) (hbr : x * y - y * x = z) (m : ℕ) :
    x ^ m * y ^ m ∈ B := by
  have hbase : x * (x * y) = (x * y + z) * x := by
    calc
      x * (x * y) = x * (y * x + z) :=
        congrArg (x * ·) ((sub_eq_iff_eq_add.mp hbr).trans (add_comm _ _))
      _ = (x * y + z) * x := by rw [mul_add, add_mul, mul_assoc, hxz.eq]
  have hshift (n : ℕ) : x ^ n * (x * y) = (x * y + n • z) * x ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = x ^ n * ((x * y + z) * x) := by rw [pow_succ, mul_assoc, hbase]
        _ = ((x * y + n • z) * x ^ n + z * x ^ n) * x := by
          rw [← mul_assoc, mul_add, ih, (hxz.pow_left n).eq]
        _ = _ := by rw [← add_mul, add_assoc, succ_nsmul, pow_succ, mul_assoc]
  induction m with
  | zero => simp
  | succ m ih =>
    have h : x ^ (m + 1) * y ^ (m + 1) = (x * y + m • z) * (x ^ m * y ^ m) := by
      calc
        _ = (x ^ m * (x * y)) * y ^ m := by
          rw [pow_succ x, pow_succ' y]; simp only [mul_assoc]
        _ = _ := by rw [hshift, mul_assoc]
    rw [h]
    exact B.mul_mem (B.add_mem hxy (B.toSubmodule.toAddSubmonoid.nsmul_mem hz m)) ih

private theorem ordered_blocks_mem {A : Type*} [Ring A] [Algebra ℂ A] {m : ℕ}
    (B : Subalgebra ℂ A) (x y : Fin m → A) (e : Fin m → ℕ)
    (hcross : ∀ i j, i ≠ j → Commute (x i) (y j))
    (hpair : ∀ i, x i ^ e i * y i ^ e i ∈ B) :
    (List.ofFn fun i => x i ^ e i).prod * (List.ofFn fun i => y i ^ e i).prod ∈ B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons]
    let X := (List.ofFn fun i : Fin m => x i.succ ^ e i.succ).prod
    let Y := (List.ofFn fun i : Fin m => y i.succ ^ e i.succ).prod
    have hcomm : Commute X (y 0 ^ e 0) := by
      apply Commute.list_prod_left
      rw [List.forall_mem_ofFn_iff]
      intro i
      exact (hcross i.succ 0 (Fin.succ_ne_zero i)).pow_pow _ _
    change (x 0 ^ e 0 * X) * (y 0 ^ e 0 * Y) ∈ B
    rw [mul_assoc, ← mul_assoc X, hcomm.eq, mul_assoc (y 0 ^ e 0), ← mul_assoc]
    exact B.mul_mem (hpair 0)
      (ih (x ∘ Fin.succ) (y ∘ Fin.succ) (e ∘ Fin.succ)
        (fun i j hij => hcross i.succ j.succ (fun h => hij (Fin.succ_injective _ h)))
        (fun i => hpair i.succ))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b : ι}

local notation "U" => UniversalEnvelopingAlgebra ℂ (positive a b)
local notation "m" => Fintype.card (Middle a b)
local notation "jₙ" => UniversalEnvelopingAlgebra.ι ℂ

/-- The middle coordinates in the finite order used for the enveloping monomials. -/
abbrev middleCoordinate (a b : ι) : Fin (Fintype.card (Middle a b)) ≃ Middle a b :=
  (Fintype.equivFin _).symm

private abbrev Z (hab : a ≠ b) : U := jₙ (centralRoot hab)
private abbrev X (i : Fin m) : U := jₙ (upperRoot (middleCoordinate a b i))
private abbrev Y (hab : a ≠ b) (i : Fin m) : U := jₙ (lowerRoot hab (middleCoordinate a b i))

private def orderRootIndices (a b : ι) :
    Fin (Fintype.card (Middle a b) + Fintype.card (Middle a b) + 1) ≃
      Option (Middle a b ⊕ Middle a b) :=
  (finSuccEquiv _).trans (Equiv.optionCongr (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (middleCoordinate a b) (middleCoordinate a b))))

private def orderedRootBasis (hab : a ≠ b) : Module.Basis (Fin (m + m + 1)) ℂ (positive a b) :=
  (positiveRootBasis hab).reindex (orderRootIndices a b).symm

private theorem orderedRootBasis_zero (hab : a ≠ b) :
    orderedRootBasis hab 0 = centralRoot hab := by
  rw [orderedRootBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  exact positiveRootBasis_none hab

private theorem orderedRootBasis_left (hab : a ≠ b) (i : Fin m) :
    orderedRootBasis hab (Fin.castAdd m i).succ = upperRoot (middleCoordinate a b i) := by
  rw [orderedRootBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  change positiveRootBasis hab
    (Option.map _ (finSuccEquiv (m + m) (Fin.castAdd m i).succ)) = _
  rw [finSuccEquiv_succ]
  change positiveRootBasis hab
    (some ((Equiv.sumCongr (middleCoordinate a b) (middleCoordinate a b))
      (finSumFinEquiv.symm (Fin.castAdd m i)))) = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  exact positiveRootBasis_inl hab _

private theorem orderedRootBasis_right (hab : a ≠ b) (i : Fin m) :
    orderedRootBasis hab (Fin.natAdd m i).succ = lowerRoot hab (middleCoordinate a b i) := by
  rw [orderedRootBasis, Module.Basis.reindex_apply, Equiv.symm_symm]
  change positiveRootBasis hab
    (Option.map _ (finSuccEquiv (m + m) (Fin.natAdd m i).succ)) = _
  rw [finSuccEquiv_succ]
  change positiveRootBasis hab
    (some ((Equiv.sumCongr (middleCoordinate a b) (middleCoordinate a b))
      (finSumFinEquiv.symm (Fin.natAdd m i)))) = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  exact positiveRootBasis_inr hab _

/-- The product with the central power first, followed by ordered upper powers and ordered
lower powers. -/
def positiveRootMonomial (hab : a ≠ b) (c : ℕ) (u v : Fin m → ℕ) : U :=
  Z hab ^ c * ((List.ofFn fun i => X i ^ u i).prod * (List.ofFn fun i => Y hab i ^ v i).prod)

theorem span_positiveRootMonomials (hab : a ≠ b) :
    Submodule.span ℂ {z : U | ∃ c u v, z = positiveRootMonomial hab c u v} = ⊤ := by
  let B := orderedPBWBasisOf (orderedRootBasis hab)
  apply top_unique
  rw [← B.span_eq]
  apply Submodule.span_mono
  rintro _ ⟨e, rfl⟩
  refine ⟨e 0, fun i => e (Fin.castAdd m i).succ, fun i => e (Fin.natAdd m i).succ, ?_⟩
  change orderedPBWBasisOf (orderedRootBasis hab) e = _
  rw [orderedPBWBasisOf_apply, orderedPBWMonomial, List.ofFn_succ, List.prod_cons, List.ofFn_add,
    List.prod_append]
  change jₙ (orderedRootBasis hab 0) ^ e 0 *
      ((List.ofFn fun i : Fin m => jₙ (orderedRootBasis hab (Fin.castAdd m i).succ) ^
        e (Fin.castAdd m i).succ).prod *
        (List.ofFn fun i : Fin m => jₙ (orderedRootBasis hab (Fin.natAdd m i).succ) ^
          e (Fin.natAdd m i).succ).prod) = _
  simp only [orderedRootBasis_zero, orderedRootBasis_left, orderedRootBasis_right,
    positiveRootMonomial]

private theorem commute_centralRoot (hab : a ≠ b) (x : positive a b) :
    Commute (Z hab) (jₙ x) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, ← LieHom.map_lie, lie_centralRoot, map_zero]

private theorem commute_upper_lower_of_ne (hab : a ≠ b) {i j : Fin m} (h : i ≠ j) :
    Commute (X i) (Y hab j) := by
  have h' : middleCoordinate a b i ≠ middleCoordinate a b j :=
    fun he => h ((middleCoordinate a b).injective he)
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, ← LieHom.map_lie,
    lie_upperRoot_lowerRoot, ite_eq_right h', map_zero]

private theorem commute_upper (i j : Fin m) : Commute (X i) (X j) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, ← LieHom.map_lie,
    lie_upperRoot_upperRoot, map_zero]

private theorem commute_lower (hab : a ≠ b) (i j : Fin m) : Commute (Y hab i) (Y hab j) := by
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, ← LieHom.map_lie,
    lie_lowerRoot_lowerRoot, map_zero]

/-- The central generator and the products of the two degree-one generators paired
at each middle coordinate. -/
def balancedRootGenerators (hab : a ≠ b) : Set U :=
  insert (Z hab) (Set.range fun i : Fin m => X i * Y hab i)

theorem balancedRootGenerators_commute (hab : a ≠ b) :
    (balancedRootGenerators hab).Pairwise Commute := by
  rintro _ (rfl | ⟨i, rfl⟩) _ (rfl | ⟨j, rfl⟩) h
  · exact (h rfl).elim
  · exact (commute_centralRoot hab _).mul_right (commute_centralRoot hab _)
  · exact ((commute_centralRoot hab _).mul_right (commute_centralRoot hab _)).symm
  · have hij : i ≠ j := by rintro rfl; exact h rfl
    exact ((commute_upper i j).mul_right (commute_upper_lower_of_ne hab hij)).mul_left
      ((commute_upper_lower_of_ne hab hij.symm).symm.mul_right (commute_lower hab i j))

theorem positiveRootMonomial_balanced_mem (hab : a ≠ b) (c : ℕ) (e : Fin m → ℕ) :
    positiveRootMonomial hab c e e ∈ Algebra.adjoin ℂ (balancedRootGenerators hab) := by
  let B := Algebra.adjoin ℂ (balancedRootGenerators hab)
  have hz : Z hab ∈ B := Algebra.subset_adjoin (Set.mem_insert _ _)
  apply B.mul_mem (B.pow_mem hz c)
  apply ordered_blocks_mem B X (Y hab) e
    (fun _ _ hij => commute_upper_lower_of_ne hab hij)
  intro i
  apply paired_power_mem B hz (Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    (commute_centralRoot hab _).symm
  rw [← Ring.lie_def, ← LieHom.map_lie, lie_upperRoot_lowerRoot, ite_eq_left rfl]

end Langlands.Algebra.RankOneMatrix
