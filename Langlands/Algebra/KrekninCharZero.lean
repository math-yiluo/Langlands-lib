import Langlands.Algebra.KrekninSolvable
import Mathlib.Algebra.Lie.BaseChange
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Automorphisms of finite order with central fixed vectors, in characteristic zero

Over a field of characteristic zero, a Lie algebra with an endomorphism `σ` of finite order
whose fixed vectors are central is solvable: after extending scalars to an algebraic closure,
which contains a primitive root of unity of the order of `σ`, this is Kreknin's theorem in the
eigenspace form. If the Lie algebra moreover has central radical (is reductive), it is abelian.
-/

noncomputable section

open LieAlgebra Finset TensorProduct

namespace Langlands.Algebra.Kreknin

variable {F : Type*} [Field F] {L : Type*} [LieRing L] [LieAlgebra F L]

section BaseChange

variable (K : Type*) [Field K] [Algebra F K]

/-- The scalar extension `K ⊗ σ` of a Lie algebra endomorphism `σ`, as a `K`-linear Lie algebra
endomorphism. -/
def lieHomBaseChange (σ : L →ₗ⁅F⁆ L) : K ⊗[F] L →ₗ⁅K⁆ K ⊗[F] L :=
  { σ.toLinearMap.baseChange K with
    map_lie' := by
      intro x y
      have h : ∀ z, σ.toLinearMap.baseChange K z = ExtendScalars.map (AlgHom.id F K) σ z := by
        intro z
        induction z using TensorProduct.inductionOn with
        | tmul a b => simp
        | add a b ha hb => rw [map_add, map_add, ha, hb]
      simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom, h, LieHom.map_lie] }

theorem lieHomBaseChange_toLinearMap (σ : L →ₗ⁅F⁆ L) :
    (lieHomBaseChange K σ).toLinearMap = σ.toLinearMap.baseChange K :=
  rfl

theorem lieHomBaseChange_pow_tmul (σ : L →ₗ⁅F⁆ L) (j : ℕ) (a : K) (x : L) :
    ((lieHomBaseChange K σ).toLinearMap ^ j) (a ⊗ₜ x) = a ⊗ₜ ((σ.toLinearMap ^ j) x) := by
  rw [lieHomBaseChange_toLinearMap, ← LinearMap.baseChange_pow, LinearMap.baseChange_tmul]

end BaseChange

/-- **Kreknin's theorem in characteristic zero.** Over a field of characteristic zero, a Lie
algebra with an endomorphism `σ` such that `σ ^ n = 1` for some `n > 0`, all of whose fixed
vectors are central, is solvable. -/
theorem isSolvable_of_pow_eq_one [CharZero F] (σ : L →ₗ⁅F⁆ L) {n : ℕ} (hn : 0 < n)
    (hσ : σ.toLinearMap ^ n = 1) (hfix : ∀ x, σ x = x → ∀ y : L, ⁅x, y⁆ = 0) :
    IsSolvable L := by
  have : NeZero n := ⟨hn.ne'⟩
  have : NeZero (n : F) := ⟨Nat.cast_ne_zero.mpr hn.ne'⟩
  let K := AlgebraicClosure F
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot K n
  let σK := lieHomBaseChange K σ
  have hσK : σK.toLinearMap ^ n = 1 := by
    rw [lieHomBaseChange_toLinearMap, ← LinearMap.baseChange_pow, hσ, LinearMap.baseChange_one]
  have hcenL : ∀ x y : L, ⁅∑ j ∈ range n, (σ.toLinearMap ^ j) x, y⁆ = 0 :=
    fun x y => hfix _ (apply_sum_pow hσ x) y
  have hcen : ∀ X Y : K ⊗[F] L, ⁅∑ j ∈ range n, (σK.toLinearMap ^ j) X, Y⁆ = 0 := by
    intro X Y
    induction X using TensorProduct.inductionOn with
    | tmul a x =>
      induction Y using TensorProduct.inductionOn with
      | tmul b y =>
        simp_rw [σK, lieHomBaseChange_pow_tmul]
        rw [← TensorProduct.tmul_sum, ExtendScalars.bracket_tmul, hcenL, tmul_zero]
      | add Y Y' h h' => rw [lie_add, h, h', add_zero]
    | add X X' h h' => simp only [map_add, Finset.sum_add_distrib, add_lie, h, h', add_zero]
  have : IsSolvable (K ⊗[F] L) := isSolvable hω hσK hcen
  exact (LieAlgebra.isSolvable_tensorProduct_iff (R := F) (L := L) (A := K)).mp this

/-- **Reductive Lie algebras with an automorphism of finite order with central fixed vectors
are abelian.** Over a field of characteristic zero, a Lie algebra whose radical is its centre,
with an endomorphism `σ` such that `σ ^ n = 1` for some `n > 0` and all of whose fixed vectors
are central, is abelian. -/
theorem isLieAbelian_of_pow_eq_one [CharZero F] [HasCentralRadical F L] (σ : L →ₗ⁅F⁆ L)
    {n : ℕ} (hn : 0 < n) (hσ : σ.toLinearMap ^ n = 1)
    (hfix : ∀ x, σ x = x → ∀ y : L, ⁅x, y⁆ = 0) : IsLieAbelian L := by
  have := isSolvable_of_pow_eq_one σ hn hσ hfix
  rw [isLieAbelian_iff_center_eq_top F, ← radical_eq_center, radical_eq_top_of_isSolvable]

end Langlands.Algebra.Kreknin
