import Langlands.Shimura.Unitary.KottwitzSplitSelfDualConjugation
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Opposite

/-! # Lengths of matrix rings and their finite products

The length of a ring as a left module over itself is invariant under ring isomorphisms and
additive over finite products of rings. The ring `M_m(D)` of `m × m` matrices over a division
ring `D` has length `m`: it is isomorphic to the endomorphism ring of a vector space of
dimension `m` over `Dᵐᵒᵖ`, which as a module over itself is the direct sum of `m` copies of the
simple module given by the vector space. -/

noncomputable section

namespace Langlands.Algebra

/-- A bijective semilinear map along a surjective ring homomorphism preserves length. -/
theorem length_eq_of_bijective_semilinear {R S M N : Type*} [Ring R] [Ring S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {σ : R →+* S}
    [RingHomSurjective σ] (f : M →ₛₗ[σ] N) (hf : Function.Bijective f) :
    Module.length R M = Module.length S N := by
  rw [Module.length, Module.length, WithBot.unbot_inj,
    Order.krullDim_eq_of_orderIso (Submodule.orderIsoMapComapOfBijective f hf)]

/-- The length of a finite product of rings, as a module over itself, is the sum of the lengths
of the factors. -/
theorem length_self_pi {ι : Type*} [Fintype ι] (A : ι → Type*) [∀ i, Ring (A i)] :
    Module.length (∀ i, A i) (∀ i, A i) = ∑ i, Module.length (A i) (A i) := by
  classical
  let R := ∀ i, A i
  let inst : ∀ i, Module R (A i) := fun i => Module.compHom (A i) (Pi.evalRingHom A i)
  let instP : Module R (∀ i, A i) := Pi.module ι A R
  have h1 : Module.length R R = @Module.length R (∀ i, A i) _ _ instP :=
    @length_eq_of_bijective_semilinear R R R (∀ i, A i) _ _ _ _ _ instP (RingHom.id R) _
      (@LinearMap.mk R R _ _ (RingHom.id R) R (∀ i, A i) _ _ _ instP
        ⟨id, fun _ _ => rfl⟩ fun _ _ => rfl) Function.bijective_id
  have h2 : ∀ i, @Module.length R (A i) _ _ (inst i) = Module.length (A i) (A i) := by
    intro i
    have : RingHomSurjective (Pi.evalRingHom A i) :=
      ⟨fun a => ⟨Pi.single i a, Pi.single_eq_same _ _⟩⟩
    exact @length_eq_of_bijective_semilinear R (A i) (A i) (A i) _ _ _ (inst i) _ _
      (Pi.evalRingHom A i) this
      (@LinearMap.mk R (A i) _ _ (Pi.evalRingHom A i) (A i) (A i) _ _ (inst i) _
        ⟨id, fun _ _ => rfl⟩ fun _ _ => rfl) Function.bijective_id
  change Module.length R R = _
  rw [h1, @Module.length_pi_of_fintype R _ ι _ A _ inst]
  exact Finset.sum_congr rfl fun i _ => h2 i

/-- The endomorphism ring of an `m`-dimensional coordinate space over a division ring has
length `m` as a module over itself. -/
theorem length_end_pi (D : Type*) [DivisionRing D] (m : ℕ) [NeZero m] :
    Module.length (Module.End D (Fin m → D)) (Module.End D (Fin m → D)) = m := by
  let b := Pi.basisFun D (Fin m)
  let e : Module.End D (Fin m → D) ≃ₗ[Module.End D (Fin m → D)] (Fin m → Fin m → D) :=
    { toFun := fun f j => f (b j)
      invFun := fun v => b.constr ℕ v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun f => b.ext fun j => b.constr_basis ℕ _ j
      right_inv := fun v => funext fun j => b.constr_basis ℕ v j }
  rw [e.length_eq, Module.length_pi_of_fintype, Module.length_eq_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- The ring of `m × m` matrices over a division ring has length `m` as a module over
itself. -/
theorem length_matrix (D : Type*) [DivisionRing D] (m : ℕ) [NeZero m] :
    Module.length (Matrix (Fin m) (Fin m) D) (Matrix (Fin m) (Fin m) D) = m := by
  let e : Matrix (Fin m) (Fin m) D ≃+* Module.End Dᵐᵒᵖ (Fin m → Dᵐᵒᵖ) :=
    ((RingEquiv.opOp D).trans (RingEquiv.moduleEndSelf Dᵐᵒᵖ)).mapMatrix.trans
      (endVecRingEquivMatrixEnd (Fin m) Dᵐᵒᵖ Dᵐᵒᵖ).symm
  rw [Langlands.Shimura.length_self_eq_of_ringEquiv e, length_end_pi]

/-- A ring isomorphic to a finite product of rings `Bᵢ ≅ M_{mᵢ}(Dᵢ)` with `mᵢ ≠ 0` has length
`∑ᵢ mᵢ` as a module over itself. -/
theorem length_toNat_eq_sum {A : Type*} [Ring A] {ι : Type*} [Fintype ι] {B : ι → Type*}
    [∀ i, Ring (B i)] (e : A ≃+* ∀ i, B i) (m : ι → ℕ) [∀ i, NeZero (m i)] (D : ι → Type*)
    [∀ i, DivisionRing (D i)] (hB : ∀ i, Nonempty (B i ≃+* Matrix (Fin (m i)) (Fin (m i)) (D i))) :
    (Module.length A A).toNat = ∑ i, m i := by
  rw [Langlands.Shimura.length_self_eq_of_ringEquiv e, length_self_pi]
  have h : ∀ i, Module.length (B i) (B i) = (m i : ℕ∞) := fun i => by
    rw [Langlands.Shimura.length_self_eq_of_ringEquiv (hB i).some, length_matrix]
  simp only [h]
  rw [← Nat.cast_sum, ENat.toNat_natCast]

end Langlands.Algebra
