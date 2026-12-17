import Langlands.Endoscopy.GlobalPacket.Blocks
import Langlands.Global.AdelicGroupLocalPoints
import Mathlib.Algebra.BigOperators.Finprod

/-! # The discrete block root-number character -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GlobalPacket
open Langlands.Global Packet Parameter.GlobalGL

universe u v

variable {E : Type u} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)]
  {c : E ≃+* E} {s : Blocks c}

/-- Scalar input to the finite calculation. Only the pair of GL classes,
not the two Arthur lengths, enters the local central value. -/
structure PairFactors (s : Blocks c) where
  value : Place E → ∀ {m n : ℕ+}, FixedClass c m → FixedClass c n → ℂ
  finite : ∀ i j : s.Index, i ≠ j →
    Function.HasFiniteMulSupport (fun w => value w i.val.label j.val.label)

namespace PairFactors
variable (R : PairFactors s)

def root (i j : s.Index) : ℂ := ∏ᶠ w, R.value w i.val.label j.val.label

theorem root_prod {i j : s.Index} (h : i ≠ j) :
    R.root i j = ∏ w ∈ (R.finite i j h).toFinset, R.value w i.val.label j.val.label :=
  finprod_eq_prod_of_mulSupport_subset _ (fun _ hw => (R.finite i j h).mem_toFinset.mpr hw)

/-- GL identities on the global products for different blocks. -/
structure Signs : Prop where
  symm : ∀ i j, i ≠ j → R.root i j = R.root j i
  square : ∀ i j, i ≠ j → R.root i j ^ 2 = 1

/-- A sufficient GL input using place transport and the central functional
equation for simultaneous contragredients. -/
theorem signs_of_dual (σ : Place E ≃ Place E)
    (dual : s.Index → s.Index → Place E → ℂ)
    (swap : ∀ i j : s.Index, i ≠ j → ∀ w, R.value w i.val.label j.val.label =
      R.value w j.val.label i.val.label)
    (transport : ∀ i j : s.Index, i ≠ j → ∀ w,
      dual i j (σ w) = R.value w i.val.label j.val.label)
    (fe : ∀ i j : s.Index, i ≠ j → R.root i j * (∏ᶠ w, dual i j w) = 1) : R.Signs := by
  refine ⟨fun i j hij => finprod_congr (swap i j hij), ?_⟩
  intro i j hij
  have hd : (∏ᶠ w, dual i j w) = R.root i j := by
    rw [← finprod_comp_equiv σ]
    exact finprod_congr (transport i j hij)
  simpa only [sq, hd] using fe i j hij

/-- Unweighted and weighted parities, with no diagonal contribution. -/
def bit (i j : s.Index) : ZMod 2 := if i = j ∨ R.root i j = 1 then 0 else 1

def weight (i j : s.Index) : ZMod 2 :=
  R.bit i j * (↑(min (i.val.n : ℕ) (j.val.n : ℕ)) : ZMod 2)

def row (i : s.Index) : ZMod 2 := ∑ j, R.weight i j

def form : A s.Index →ₗ[ZMod 2] ZMod 2 where
  toFun x := ∑ i, x i * R.row i
  map_add' _ _ := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum, mul_assoc]

variable {R} (h : R.Signs)
namespace Signs
include h

theorem weight_symm (i j : s.Index) : R.weight i j = R.weight j i := by
  by_cases hij : i = j
  · subst j; rfl
  simp only [weight, bit, hij, Ne.symm hij, h.symm i j hij, min_comm (i.val.n : ℕ)]

theorem central : R.form (z s.Index) = 0 := by
  change ∑ i, (1 : ZMod 2) * R.row i = 0
  simp only [one_mul, row]
  rw [← Fintype.sum_prod_type' R.weight]
  refine Finset.sum_involution (fun p _ => p.swap) ?_ ?_ (by simp) (by simp)
  · rintro ⟨i,j⟩ _
    change R.weight i j + R.weight j i = 0
    rw [h.weight_symm i j, CharTwo.add_self_eq_zero]
  · rintro ⟨i,j⟩ _ hn he
    have hij : j = i := congrArg Prod.fst he
    subst j
    exact hn (by simp [weight, bit])

theorem descends : s.family.centralRelations ≤ LinearMap.ker R.form := by
  refine s.family.descends _ ?_ h.central
  intro i j hij
  change i = j at hij
  rw [hij]

/-- Global root-number character on the common component quotient. -/
def epsilon (h : R.Signs) : AddChar s.family.Full ℂ :=
  parityCharacter.compAddMonoidHom (s.family.centralRelations.liftQ R.form h.descends).toAddMonoidHom

def epsilonSp (h : R.Signs) : AddChar s.family.Sp ℂ :=
  h.epsilon.compAddMonoidHom s.family.spMap.toAddMonoidHom

def epsilonEven (h : R.Signs) (hz : s.family.det (z s.Index) = 0) :
    AddChar (s.family.SOEven hz) ℂ :=
  h.epsilon.compAddMonoidHom (s.family.evenMap hz).toAddMonoidHom

theorem epsilon_mk (x : A s.Index) :
    h.epsilon (s.family.centralRelations.mkQ x) = parityCharacter (R.form x) := rfl

theorem weight_sign (i j : s.Index) (hij : i ≠ j) :
    parityCharacter (R.weight i j) = R.root i j ^ min (i.val.n : ℕ) (j.val.n : ℕ) := by
  rcases sq_eq_one_iff.mp (h.square i j hij) with hp | hn
  · simp [weight, bit, hp]
  · simp [weight, bit, hn, hij, show (-1 : ℂ) ≠ 1 by norm_num, parityCharacter_natCast]

omit h in
theorem parity_sum {ι : Type*} (f : ι → ZMod 2) (S : Finset ι) :
    parityCharacter (∑ i ∈ S, f i) = ∏ i ∈ S, parityCharacter (f i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi,
      AddChar.map_add_eq_mul, ih]

theorem row_sign (i : s.Index) : parityCharacter (R.row i) =
    ∏ j ∈ Finset.univ.erase i, R.root i j ^ min (i.val.n : ℕ) (j.val.n : ℕ) := by
  rw [row, parity_sum, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
  have hii : R.weight i i = 0 := by simp [weight,bit]
  rw [hii, AddChar.map_zero_eq_one, mul_one]
  exact Finset.prod_congr rfl fun j hj => h.weight_sign i j (Finset.mem_erase.mp hj).1.symm

theorem epsilon_gen (i : s.Index) : h.epsilon (s.family.gen i) =
    ∏ j ∈ Finset.univ.erase i, R.root i j ^ min (i.val.n : ℕ) (j.val.n : ℕ) := by
  rw [GoodFamily.gen, h.epsilon_mk, ← h.row_sign]
  simp [form,e]

theorem epsilon_formula (x : A s.Index) :
    h.epsilon (s.family.centralRelations.mkQ x) =
      ∏ i with x i ≠ 0, ∏ j ∈ Finset.univ.erase i,
        R.root i j ^ min (i.val.n : ℕ) (j.val.n : ℕ) := by
  rw [epsilon_mk, Finset.prod_filter]
  change parityCharacter (∑ i, x i * R.row i) = _
  rw [parity_sum]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h₂ : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases h₂ (x i) with hi | hi <;> simp [hi,h.row_sign]

end Signs

namespace Signs
variable {t : Blocks c} {T : PairFactors t}

/-- Comparison on representatives, also applicable on either determinant kernel.
The pair relation is the central functional equation for a dual matching. -/
theorem compare (h : R.Signs) (k : T.Signs) (f : s.Index ≃ t.Index)
    (length : ∀ i, (f i).val.n = i.val.n)
    (fe : ∀ i j, i ≠ j → R.root i j * T.root (f i) (f j) = 1)
    (x : A s.Index) (y : A t.Index) (hy : ∀ i, y (f i) = x i) :
    h.epsilon (s.family.centralRelations.mkQ x) =
    k.epsilon (t.family.centralRelations.mkQ y) := by
  have hw (i j) : R.weight i j = T.weight (f i) (f j) := by
    by_cases hij : i = j
    · subst j; simp [weight,bit]
    have he : R.root i j = T.root (f i) (f j) := by
      calc
        R.root i j = R.root i j * (R.root i j * T.root (f i) (f j)) := by rw [fe i j hij, mul_one]
        _ = _ := by rw [← mul_assoc, ← sq, h.square i j hij, one_mul]
    simp only [weight, bit, f.injective.eq_iff, length, he]
  rw [h.epsilon_mk, k.epsilon_mk]
  congr 1
  change (∑ i, x i * R.row i) = ∑ i, y i * T.row i
  rw [← Equiv.sum_comp f]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hy, row, row, ← Equiv.sum_comp f (T.weight (f i))]
  simp only [hw]

end Signs
end PairFactors
end Langlands.Endoscopy.GlobalPacket
