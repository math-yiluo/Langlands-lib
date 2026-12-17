import Langlands.Ngo.GoodCharacteristic
import Langlands.Ngo.ToralDilation
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-! # Nonvanishing of the discriminant in good characteristic -/

universe u

namespace Langlands.Ngo

variable {k : Type u} [Field k]

theorem symmetricAlgebra_domain_over_field (k M : Type u) [Field k] [AddCommGroup M] [Module k M] :
    IsDomain (SymmetricAlgebra k M) :=
  (SymmetricAlgebra.equivMvPolynomial (Module.Free.chooseBasis k M)).toRingEquiv.toMulEquiv.isDomain

theorem rootDiscriminant_ne_zero_of_goodCharacteristic
    {I X Y : Type u} [Finite I] [AddCommGroup X] [AddCommGroup Y]
    {P : RootDatum I X Y} {b : P.Base} (hc : GoodCharacteristic k b) :
    rootDiscriminant k P ≠ 0 := by
  classical
  let _ := Fintype.ofFinite I
  have : IsDomain (toralAlgebra k X) := symmetricAlgebra_domain_over_field k _
  suffices (rootDiscriminant k P).val ≠ 0 from fun h => this (congrArg Subtype.val h)
  rw [rootDiscriminant_val]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have htwo : (2 : k) ≠ 0 := by
    let _ : Nonempty I := ⟨i⟩
    obtain ⟨j, hj⟩ := b.support_nonempty
    have hbound : 2 ≤ coxeterBound b := by
      have h := Finset.le_sup (f := fun i => (b.height i + 1).toNat) (Finset.mem_univ j)
      rw [b.height_one_of_mem_support hj] at h
      exact h
    intro h
    have hd : ringChar k ∣ 2 := ringChar.dvd (by simpa using h)
    have hl := Nat.le_of_dvd (by decide : 0 < 2) hd
    rcases hc with h0 | hp
    · simp [h0] at hd
    · omega
  let l : X →ₗ[ℤ] k := (Algebra.linearMap ℤ k).comp (P.coroot' i)
  let f := SymmetricAlgebra.lift (l.liftBaseChange k)
  intro h
  apply htwo
  have he := congrArg f h
  simpa [f, toralLinear, l, RootPairing.coroot', P.root_coroot_two] using he

end Langlands.Ngo
