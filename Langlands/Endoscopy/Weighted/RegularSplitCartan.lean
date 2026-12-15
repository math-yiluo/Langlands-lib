import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.RootSystem.Defs
import Mathlib.LinearAlgebra.TensorProduct.Lift

/-! # Regular split Cartan values for prescribed jets -/

open scoped TensorProduct

noncomputable section

namespace Langlands.Endoscopy.Weighted

/-- Avoiding a family of hyperplanes indexed by fewer elements than the field has. -/
def FiniteFieldAvoidanceStatement : Prop :=
  ∀ (k : Type*) [Field k] [Finite k] (V : Type*) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (I : Type*) [Finite I] (f : I → V →ₗ[k] k),
    (∀ i, f i ≠ 0) → Nat.card I < Nat.card k → ∃ v : V, ∀ i, f i v ≠ 0

/-- The Lie algebra of the split torus in the cocharacter lattice model. -/
abbrev SplitCartan (k : Type*) [Field k] (Y : Type*) [AddCommGroup Y] := k ⊗[ℤ] Y

/-- Extend the integral root functional on cocharacters to the split Cartan. -/
def rootDifferential (k : Type*) [Field k] {I X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum I X Y) (i : I) : SplitCartan k Y →ₗ[k] k :=
  ((Algebra.linearMap ℤ k).comp (P.root' i)).liftBaseChange k

/-- Regularity for the full ambient family of roots. -/
def IsRegularSplitCartan {k I X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum I X Y) (t : SplitCartan k Y) : Prop :=
  ∀ i, rootDifferential k P i t ≠ 0

/-- Each coroot witnesses nonvanishing away from characteristic two. For every finite
residue field of odd characteristic the same root count bounds the size needed for existence. -/
def RegularSplitCartanStatement : Prop :=
  ∀ (I X Y : Type*) [Finite I] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum I X Y) (k : Type*) [Field k] [NeZero (2 : k)],
    (∀ i, rootDifferential k P i (1 ⊗ₜ[ℤ] P.coroot i) = 2 ∧ rootDifferential k P i ≠ 0) ∧
    (∀ [Finite k], Nat.card I < Nat.card k → ∃ t : SplitCartan k Y, IsRegularSplitCartan P t)

/-- One root from each opposite pair for the diagonal torus of split `Sp₄`. -/
def cTwoForms (k : Type*) [Field k] : Fin 4 → k × k →ₗ[k] k :=
  let x := LinearMap.fst k k k
  let y := LinearMap.snd k k k
  ![(2 : k) • x, (2 : k) • y, x + y, x - y]

/-- The Weyl order test passes, yet the four kernels cover the plane. -/
def CTwoObstruction : Prop :=
  (¬ (3 : ℕ) ∣ 8) ∧
  (∀ i, ∃ t : ZMod 3 × ZMod 3, cTwoForms (ZMod 3) i t ≠ 0) ∧
  ¬ ∃ t : ZMod 3 × ZMod 3, ∀ i, cTwoForms (ZMod 3) i t ≠ 0

example : CTwoObstruction := by
  unfold CTwoObstruction
  simp only [not_exists, Prod.exists]
  decide

end Langlands.Endoscopy.Weighted
