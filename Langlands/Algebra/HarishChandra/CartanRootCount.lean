import Langlands.Algebra.HarishChandra.ReductiveCartanRoots

/-! # Dimension of a reductive Lie algebra: rank plus number of roots -/

set_option autoImplicit false

noncomputable section

open LieAlgebra LieModule

namespace Langlands.Algebra.HarishChandra

variable {k L : Type*} [Field k] [CharZero k] [IsAlgClosed k]
  [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

omit [CharZero k] [IsAlgClosed k] in
/-- If the weight spaces of a Cartan subalgebra `H` span `L`, the zero weight space is `H` and
every nonzero weight space that occurs is a line, then `dim L` is `dim H` plus the number of
nonzero weights that occur. -/
theorem CartanRootDecomposition.finrank_eq {H : LieSubalgebra k L} [H.IsCartanSubalgebra]
    (hR : CartanRootDecomposition H) :
    Module.finrank k L =
      Module.finrank k H + Nat.card {α : H → k // α ≠ 0 ∧ weightSpace L α ≠ ⊥} := by
  classical
  let W (ψ : H → k) : Submodule k L := weightSpace L ψ
  have hIndep : iSupIndep W :=
    (LieSubmodule.iSupIndep_toSubmodule.mpr (iSupIndep_genWeightSpace k H L)).mono
      (fun ψ => weightSpace_le_genWeightSpace L ψ)
  have hSum : (⨆ ψ, W ψ) = ⊤ := by
    rw [← LieSubmodule.iSup_toSubmodule, hR.span_weights]
    rfl
  have hInternal := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hIndep hSum
  let B (ψ : H → k) := Module.finBasis k (W ψ)
  let c := hInternal.collectedBasis B
  let I := Σ ψ : H → k, Fin (Module.finrank k (W ψ))
  have : Finite I := Module.Finite.finite_basis c
  let R := {α : H → k // α ≠ 0 ∧ weightSpace L α ≠ ⊥}
  have hW0 : Module.finrank k (W 0) = Module.finrank k H := by
    have h := hR.zero_weight
    change W 0 = H.toSubmodule at h
    rw [h]
    rfl
  let f : {i : I // ¬ i.1 = 0} → R := fun i => ⟨i.1.1, i.2, fun h => by
    have h0 : Module.finrank k (W i.1.1) = 0 := by
      change Module.finrank k (weightSpace L i.1.1 : Submodule k L) = 0
      rw [h, LieSubmodule.bot_toSubmodule, finrank_bot]
    have := i.1.2.2
    omega⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨⟨a, x⟩, ha⟩ ⟨⟨b, y⟩, hb⟩ h
      have hab : a = b := congrArg Subtype.val h
      subst hab
      have h1 : Module.finrank k (W a) = 1 :=
        hR.finrank_weight a ha (f ⟨⟨a, x⟩, ha⟩).2.2
      have hxy : x = y := Fin.ext (by have := x.2; have := y.2; omega)
      subst hxy
      rfl
    · rintro ⟨α, hα, hn⟩
      have h1 : Module.finrank k (W α) = 1 := hR.finrank_weight α hα hn
      exact ⟨⟨⟨α, ⟨0, by omega⟩⟩, hα⟩, rfl⟩
  rw [Module.finrank_eq_nat_card_basis c, ← hW0,
    Nat.card_congr (Equiv.sumCompl (fun i : I => i.1 = 0)).symm, Nat.card_sum,
    Nat.card_congr (Equiv.sigmaSubtype (β := fun ψ : H → k => Fin (Module.finrank k (W ψ))) 0),
    Nat.card_congr (Equiv.ofBijective f hf), Nat.card_eq_fintype_card, Fintype.card_fin]

/-- For a Cartan subalgebra of a finite-dimensional Lie algebra over an algebraically closed field
of characteristic zero whose radical is central, `dim L = dim H + #roots`. -/
theorem finrank_eq_finrank_cartan_add_card [HasCentralRadical k L]
    (H : LieSubalgebra k L) [H.IsCartanSubalgebra] :
    Module.finrank k L =
      Module.finrank k H + Nat.card {α : H → k // α ≠ 0 ∧ weightSpace L α ≠ ⊥} :=
  (cartanRootDecomposition H).finrank_eq

end Langlands.Algebra.HarishChandra
