import Langlands.Stabilization.Local.Weighted.Expansions.TorusNormImage
import Langlands.Stabilization.Local.Weighted.Expansions.SplitNormKernel
import Langlands.GroupScheme.Torus.WeilRestrictionSeparableNorm

/-! # The tensor norm equations at the ground field and after splitting -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open scoped TensorProduct Classical
open GroupScheme.WeilGm

universe u

namespace NormRows

variable {I M : Type} {J T A : Type u} [CommGroup T] [CommGroup A]

/-- The row homomorphisms collected at one block. -/
def row {Y : M → Type u} [∀ m, CommGroup (Y m)] (ν : ∀ m, Y m →* A) :
    (∀ m, Y m) →* (M → A) where
  toFun y m := ν m (y m)
  map_one' := funext fun m => map_one (ν m)
  map_mul' y z := funext fun m => map_mul (ν m) (y m) (z m)

/-- Each block projects to `I` coordinates and these projections multiply. -/
def product [Fintype J] {Y : J → M → Type u} [∀ j m, CommGroup (Y j m)]
    (φ : (I → A) →* (M → A)) (ν : ∀ j m, Y j m →* A) :
    (∀ j, torusPullback φ (row (ν j))) →* (I → A) where
  toFun w := ∏ j, (w j).val.1
  map_one' := by change (∏ _ : J, (1 : I → A)) = 1; simp
  map_mul' _ _ := Finset.prod_mul_distrib

/-- Pull the product back to `T`. -/
abbrev pull [Fintype J] {Y : J → M → Type u} [∀ j m, CommGroup (Y j m)] (i : T →* (I → A))
    (φ : (I → A) →* (M → A)) (ν : ∀ j m, Y j m →* A) :=
  torusPullback (D := ∀ j, torusPullback φ (row (ν j))) i (product φ ν)

variable {K : Type u} [Field K] (E : J → M → IntermediateField K (AlgebraicClosure K))

/-- The embedding set in each row. -/
abbrev Emb (j : J) (m : M) := E j m →ₐ[K] AlgebraicClosure K

/-- Use the commutative monoid structure of the tensor product for its units. -/
scoped instance tensorUnitGroup {k B S : Type u} [Field k] [CommRing B] [CommRing S]
    [Algebra k B] [Algebra k S] : CommGroup (B ⊗[k] S)ˣ :=
  @Units.instCommGroupUnits (B ⊗[k] S) (inferInstance : CommMonoid (B ⊗[k] S))

/-- Equations on the units of the restriction of scalars, over `R`. -/
abbrev Points [Fintype J] {R : Type u} [CommRing R] [Algebra K R] (i : T →* (I → Rˣ))
    (φ : (I → Rˣ) →* (M → Rˣ)) :=
  pull (Y := fun j m => (E j m ⊗[K] R)ˣ) i φ (fun j m => Algebra.tensorNormUnits K (E j m) R)

/-- Evaluation at the ground field. -/
def ground (L : IntermediateField K (AlgebraicClosure K)) : (L ⊗[K] K)ˣ ≃* Lˣ :=
  Units.mapEquiv (((Algebra.TensorProduct.comm K L K).trans
    (Algebra.TensorProduct.lid K L)).toMulEquiv)

/-- Evaluation at all embeddings over a split coefficient algebra. -/
def coords [CharZero K] (L : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K L]
    (R : Type u) [CommRing R] [Algebra K R] [Algebra (AlgebraicClosure K) R]
    [IsScalarTower K (AlgebraicClosure K) R] :
    (L ⊗[K] R)ˣ ≃* ((L →ₐ[K] AlgebraicClosure K) → Rˣ) :=
  (Units.mapEquiv (decompositionTensorEquiv K (AlgebraicClosure K) L R _
    (separableEmbeddingDecomposition K L (AlgebraicClosure K)
      (fun _ => IsAlgClosed.splits _))).toMulEquiv).trans MulEquiv.piUnits

end NormRows

open NormRows

/-- Both identifications preserve the base and block coordinates, with
explicit formulas on every tensor unit. -/
def NormBaseChangeStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K] {I : Type} [Fintype I] {N : ℕ}
    {J : Type u} [Fintype J]
    (E : J → (I → ZMod N) → IntermediateField K (AlgebraicClosure K))
    [∀ j m, FiniteDimensional K (E j m)] {T : Type u} [CommGroup T],
    (∀ i : T →* (I → Kˣ),
      ∃ b : Points E i (monomialRows I N K) ≃* torusPullback i (normBlockProduct E),
        (∀ w, (b w).val.1 = w.val.1) ∧
        (∀ w j, ((b w).val.2 j).val.1 = (w.val.2 j).val.1) ∧
        (∀ w j m, ((b w).val.2 j).val.2 m = ground (E j m) ((w.val.2 j).val.2 m))) ∧
    ∀ (R : Type u) [CommRing R] [Algebra K R] [Algebra (AlgebraicClosure K) R]
      [IsScalarTower K (AlgebraicClosure K) R] (i : T →* (I → Rˣ))
      (φ : (I → Rˣ) →* ((I → ZMod N) → Rˣ)),
      ∃ b : Points E i φ ≃* SplitNorm.solutions (Emb E) i φ,
        (∀ w, (b w).val.1 = w.val.1) ∧
        (∀ w j, (b w).val.2.1 j = (w.val.2 j).val.1) ∧
        (∀ w j m, (b w).val.2.2 j m = coords (E j m) R ((w.val.2 j).val.2 m))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.NormBaseChangeStatement
