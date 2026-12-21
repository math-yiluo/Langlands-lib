import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGrades
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! # Duality, symmetry and conjugation of archimedean tensor factors -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor Langlands.LocalFactor.Archimedean

private theorem prod_flat {α β : Type*} (xs : List α) (f : α → List β) (g : β → ℂ) :
    ((xs.flatMap f).map g).prod = (xs.map fun x => ((f x).map g).prod).prod := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons, List.map_append, List.prod_append, ih,
      List.map_cons, List.prod_cons]

private theorem prod_swap {α β : Type*} (xs : List α) (ys : List β) (f : α → β → ℂ) :
    (xs.map fun x => (ys.map (f x)).prod).prod =
    (ys.map fun y => (xs.map fun x => f x y).prod).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.prod_cons, ih, List.prod_map_mul]

private theorem regular_ext {X Y : RegularL} (h : X.L = Y.L) : X = Y := by
  cases X
  cases Y
  cases h
  rfl

private theorem inv_product {G : Type*} [Group G] [TopologicalSpace G] (χ ψ : G →ₜ* ℂˣ) :
    (χ * ψ)⁻¹ = χ⁻¹ * ψ⁻¹ := by
  ext x
  exact congrArg Units.val (mul_inv (χ x) (ψ x))

namespace ComplexBlocks

variable (X Y : ComplexBlocks)

private theorem comm (x y : ComplexCharacterData) : (x.mul y).lFactor = (y.mul x).lFactor := by
  simp only [ComplexCharacterData.lFactor, ComplexCharacterData.mul,
    add_comm x.weight y.weight, add_comm x.exponent y.exponent]

theorem pair_comm : (X.pair Y).factor = (Y.pair X).factor := by
  apply regular_ext
  apply ReciprocalEntire.ext
  funext s
  simp only [factor, pair, complexPairBlocks, denominator_complexLFactor, prod_flat,
    List.map_map, Function.comp_def]
  rw [prod_swap]
  simp only [comm]

private theorem dual_mul (x y : ComplexCharacterData) :
    (x.mul y).inverse = x.inverse.mul y.inverse := by
  simp only [ComplexCharacterData.mul, ComplexCharacterData.inverse, inv_product, neg_add]

theorem pair_dual : (X.pair Y).dual = X.dual.pair Y.dual := by
  simp only [pair, dual, complexPairBlocks, List.map_flatMap, List.flatMap_map, List.map_map,
    Function.comp_def, dual_mul]

private theorem conj_mul (x y : ComplexCharacterData) :
    (x.conj.mul y.conj).lFactor = (x.mul y).lFactor := by
  simp only [ComplexCharacterData.lFactor, ComplexCharacterData.mul, ComplexCharacterData.conj,
    ← neg_add, Int.natAbs_neg]

theorem pair_conjugate : (X.conjugate.pair Y.conjugate).factor = (X.pair Y).factor := by
  apply regular_ext
  apply ReciprocalEntire.ext
  funext s
  simp only [factor, pair, conjugate, complexPairBlocks, denominator_complexLFactor, prod_flat,
    List.map_map, Function.comp_def, conj_mul]

theorem dual_conjugate : X.conjugate.dual = X.dual.conjugate := by
  have h (x : ComplexCharacterData) : x.conj.inverse = x.inverse.conj := rfl
  simp only [dual, conjugate, List.map_map, Function.comp_def, h]

theorem conjugate_conjugate : X.conjugate.conjugate = X := by
  have h (x : ComplexCharacterData) : x.conj.conj = x := by
    have he : (x.character.comp complexConjugation).comp complexConjugation = x.character := by
      apply ContinuousMonoidHom.ext
      intro z
      apply congrArg x.character
      apply Units.ext
      exact starRingEnd_self_apply (z : ℂ)
    simp only [ComplexCharacterData.conj, he, neg_neg]
  cases X
  simp [conjugate, Function.comp_def, h]

/-- Sign reversal for a general linear block of a real unitary group. -/
def conjugateDual : Equiv.Perm ComplexBlocks where
  toFun Z := Z.dual.conjugate
  invFun Z := Z.dual.conjugate
  left_inv Z := by simp only [dual_conjugate, dual_dual, conjugate_conjugate]
  right_inv Z := by simp only [dual_conjugate, dual_dual, conjugate_conjugate]

theorem conjugateDual_pair :
    ((conjugateDual X).pair (conjugateDual Y)).factor = (X.pair Y).dual.factor := by
  rw [pair_dual]
  exact pair_conjugate X.dual Y.dual

theorem factor_perm (h : X.blocks.Perm Y.blocks) : X.factor = Y.factor :=
  regular_ext (complexLFactor_perm h)

theorem pair_perm (X' Y' : ComplexBlocks) (hx : X.blocks.Perm X'.blocks)
    (hy : Y.blocks.Perm Y'.blocks) : (X.pair Y).factor = (X'.pair Y').factor :=
  regular_ext (complexLFactor_perm (complexPairBlocks_perm hx hy))

end ComplexBlocks

namespace RealBlocks

variable (X Y : RealBlocks)

private theorem tensor_comm (x y : RealBlock) (s : ℂ) :
    ((x.tensor y).map fun u => u.lFactor.denominator s).prod =
      ((y.tensor x).map fun u => u.lFactor.denominator s).prod := by
  cases x with
  | character a =>
    cases y with
    | character b =>
      simp only [RealBlock.tensor, List.map_cons, RealBlock.lFactor, RealCharacterData.lFactor,
        RealCharacterData.mul, add_comm a.parity b.parity, add_comm a.exponent b.exponent]
    | induced b => rfl
  | induced a =>
    cases y with
    | character b => rfl
    | induced b =>
      have h : (a.weight + -b.weight).natAbs = (b.weight + -a.weight).natAbs := by
        rw [← Int.natAbs_neg (b.weight + -a.weight), neg_add, neg_neg, add_comm]
      simp only [RealBlock.tensor, List.map_cons, RealBlock.lFactor,
        ComplexCharacterData.realInducedLFactor, ComplexCharacterData.lFactor,
        ComplexCharacterData.mul, ComplexCharacterData.conj, add_comm a.weight b.weight,
        add_comm a.exponent b.exponent, h]

theorem pair_comm : (X.pair Y).factor = (Y.pair X).factor := by
  apply regular_ext
  apply ReciprocalEntire.ext
  funext s
  simp only [factor, pair, realPairBlocks, denominator_realLFactor, prod_flat]
  rw [prod_swap]
  simp only [tensor_comm]

private theorem dual_tensor (x y : RealBlock) :
    (x.tensor y).map dualRealBlock = (dualRealBlock x).tensor (dualRealBlock y) := by
  cases x <;> cases y <;>
    simp only [RealBlock.tensor, dualRealBlock, List.map_cons, List.map_nil, RealCharacterData.mul,
      RealCharacterData.inverse, ComplexCharacterData.mul, ComplexCharacterData.inverse,
      ComplexCharacterData.conj, ComplexCharacterData.twistReal, inv_product, neg_add]
  all_goals rfl

theorem pair_dual : (X.pair Y).dual = X.dual.pair Y.dual := by
  simp only [pair, dual, realPairBlocks, List.map_flatMap, List.flatMap_map, dual_tensor]

theorem factor_perm (h : X.blocks.Perm Y.blocks) : X.factor = Y.factor :=
  regular_ext (realLFactor_perm h)

theorem pair_perm (X' Y' : RealBlocks) (hx : X.blocks.Perm X'.blocks)
    (hy : Y.blocks.Perm Y'.blocks) : (X.pair Y).factor = (X'.pair Y').factor :=
  regular_ext (realLFactor_perm (realPairBlocks_perm hx hy))

end RealBlocks
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors
