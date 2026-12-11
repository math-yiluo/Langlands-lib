import Langlands.BaseChange.Unitary.FrobeniusLinearEmbedding
import Langlands.BaseChange.Unitary.SimilitudeEtaleTopology
import Langlands.BaseChange.CyclicCoordinatesPower

/-! # Cycle coordinates of an unramified cyclic algebra with Frobenius wrap -/

noncomputable section

set_option autoImplicit false

open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

/-- Iterates of the automorphism intertwined with Frobenius go to powers of Frobenius. -/
theorem FrobeniusFieldEmbedding.fieldMap_pow {F B : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field B] [ValuativeRel B]
    [TopologicalSpace B] {m : ℕ} {c : B ≃+* B} (T : FrobeniusFieldEmbedding F B m c)
    (r : ℕ) (x : B) :
    T.fieldMap ((c ^ r) x) = (fractionArithmeticFrobenius F ^ r) (T.fieldMap x) := by
  induction r generalizing x with
  | zero => rfl
  | succ r ih =>
    rw [pow_succ, pow_succ]
    change T.fieldMap ((c ^ r) (c x)) =
      (fractionArithmeticFrobenius F ^ r) (fractionArithmeticFrobenius F (T.fieldMap x))
    rw [ih, T.map_frobenius]

/-- The `m`-th power of the automorphism intertwined with Frobenius is the identity. -/
theorem FrobeniusFieldEmbedding.pow_eq_one {F B : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field B] [ValuativeRel B]
    [TopologicalSpace B] {m : ℕ} {c : B ≃+* B} (T : FrobeniusFieldEmbedding F B m c) :
    c ^ m = 1 := by
  ext x
  let := T.isDomain
  let := T.isDVR
  let := T.isComplete
  have hinj : Function.Injective T.fieldMap :=
    @Topology.IsEmbedding.injective _ _ _ (frobeniusCompletionTopology F) _ T.isEmbedding
  apply hinj
  have hfix : T.fieldMap x ∈ {y | (fractionArithmeticFrobenius F ^ m) y = y} := by
    rw [T.fixedField]
    exact ⟨x, rfl⟩
  rw [T.fieldMap_pow]
  exact hfix

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

/-- A cyclic generator `σ` of degree `d` of the product of unramified fields has a power
`σ^j'`, with `j'` prime to `d`, whose cycle coordinates `x ↦ ((σ^j')^r x)_i` into one
component field `B_i` wrap around through an automorphism `c` of `B_i` over `F` that is
intertwined with arithmetic Frobenius by an `F`-linear Frobenius embedding of `B_i`. -/
theorem exists_frobeniusCycle (E : UnramifiedEtaleCoordinates F) {σ : E.L ≃ₐ[F] E.L} {d : ℕ}
    (h : IsCyclicAlgebra σ d) :
    ∃ (i : E.I) (k f j' : ℕ) (cB : E.B i ≃ₐ[F] E.B i)
      (T : FrobeniusFieldEmbedding F (E.B i) f cB.toRingEquiv)
      (c : E.L ≃ₐ[F] (Fin (k + 1) → E.B i)),
      (k + 1) * f = d ∧ j'.Coprime d ∧
      (∀ x : baseIntegers F,
        T.fieldMap (algebraMap F (E.B i) x) = completedBaseIntegerMap F x) ∧
      (∀ (x : E.L) (r : Fin (k + 1)), c x r = ((σ ^ j') ^ (r : ℕ)) x i) ∧
      (∀ (x : E.L) (r : Fin k), c ((σ ^ j') x) r.castSucc = c x r.succ) ∧
      (∀ x : E.L, c ((σ ^ j') x) (Fin.last k) = cB (c x 0)) := by
  classical
  let i : E.I := Classical.choice inferInstance
  let π := Pi.evalAlgHom F (fun j => E.B j) i
  have hπ : Function.Surjective π := fun x => ⟨Pi.single i x, Pi.single_eq_same i x⟩
  obtain ⟨k, f, c₀, ψ, hdeg, hψ, hc₀, -, hwrap₀⟩ := exists_cyclicCoordinates h hπ
  have hf : 0 < f := hψ.pos
  obtain ⟨cB, T, hgen, hT⟩ := exists_linearFrobeniusFieldEmbedding F (E.B i)
    (E.continuous_componentAlgebraMap i) (E.unramified i) f hf hψ.2.1
  have hpow (r : ℕ) (x : E.B i) : (cB ^ r) x = (cB.toRingEquiv ^ r) x := by
    induction r generalizing x with
    | zero => rfl
    | succ r ih =>
      rw [pow_succ, AlgEquiv.mul_apply, ih]
      rfl
  have hcBf : cB ^ f = 1 := by
    ext x
    rw [hpow]
    exact congrArg (fun φ : E.B i ≃+* E.B i => φ x) T.pow_eq_one
  obtain ⟨e, he⟩ := hgen ψ
  have hord : orderOf cB = f := by
    refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hcBf) ?_
    rw [← hψ.2.2.2.1, ← he]
    exact orderOf_pow_dvd e
  have hcop : e.Coprime f := by
    rcases Nat.eq_zero_or_pos e with he0 | he0
    · have : f = 1 := by
        rw [← hψ.2.2.2.1, ← he, he0, pow_zero, orderOf_one]
      rw [this]
      exact Nat.coprime_one_right e
    · have h₁ := orderOf_pow' cB he0.ne'
      rw [he, hψ.2.2.2.1, hord] at h₁
      have h₂ : Nat.gcd f e = 1 := by
        rcases Nat.div_eq_self.mp h₁.symm with h₃ | h₃
        · omega
        · exact h₃
      exact Nat.Coprime.symm h₂
  have hd : 0 < d := h.pos
  let : NeZero d := ⟨hd.ne'⟩
  have hfd : f ∣ d := ⟨k + 1, by rw [← hdeg, mul_comm]⟩
  obtain ⟨v, hv⟩ := ZMod.unitsMap_surjective hfd (ZMod.unitOfCoprime e hcop)⁻¹
  let j' := (v : ZMod d).val
  have hj' : j'.Coprime d := ZMod.val_coe_unit_coprime v
  have hej : (e * j') % f = 1 % f := by
    rw [← ZMod.natCast_eq_natCast_iff']
    have h₁ : ((j' : ℕ) : ZMod f) = ((ZMod.unitOfCoprime e hcop)⁻¹ : (ZMod f)ˣ) := by
      rw [← hv, ZMod.unitsMap_val, ZMod.natCast_val]
    rw [Nat.cast_mul, h₁, Nat.cast_one, ← ZMod.coe_unitOfCoprime e hcop, ← Units.val_mul,
      mul_inv_cancel, Units.val_one]
  have hψj : ψ ^ j' = cB := by
    rw [← he, ← pow_mul, ← pow_mod_orderOf, hord, hej, ← hord, pow_mod_orderOf, pow_one]
  obtain ⟨c, hc, hshift, hwrap⟩ := exists_cyclicCoordinates_pow h π hπ c₀ ψ hc₀ hwrap₀ hj'
  refine ⟨i, k, f, j', cB, T, c, hdeg, hj', hT, hc, hshift, fun x => ?_⟩
  rw [hwrap, hψj]

end UnramifiedEtaleCoordinates

end Langlands.BaseChange.Unitary
