import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Induction.Parabolic
import Langlands.Representation.Jacquet.Parabolic
import Mathlib.LinearAlgebra.Dimension.Free

/-! # The induction–Jacquet term of a trivial line -/

noncomputable section

open Langlands.GeneralLinear Langlands.Induction

namespace Langlands.BaseChange

universe u v

private theorem parabolicJacquetRelations_eq_bot {F : Type u} [Field F] [TopologicalSpace F]
    {n : ℕ} (B : BlockShape n) {V : Type v} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear n F) V) (hρ : ∀ g x, ρ g x = x) :
    Jacquet.relations (ρ.comp (B.parabolic F).subtype) (B.unipotentRadical F) = ⊥ := by
  rw [Jacquet.relations_eq_span]
  apply le_antisymm (Submodule.span_le.mpr ?_) bot_le
  rintro _ ⟨⟨g, x⟩, rfl⟩
  change ρ g.val.val x - x ∈ (⊥ : Submodule ℂ V)
  rw [hρ, sub_self]
  exact Submodule.zero_mem _

/-- On a trivial smooth line the inverse half-modulus in normalized
Jacquet restriction cancels the half-modulus of normalized induction.
The output is smooth induction of the trivial parabolic character. -/
def NormalizedInductionJacquetTrivialStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (T : F.TopologicalData)
    (n : ℕ) (B : BlockShape n),
    letI := T.topology
    letI := T.generalLinearTopologicalGroup n
    ∀ (V : Type v) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear n F.Carrier) V),
      (∀ g x, ρ g x = x) → Module.finrank ℂ V = 1 →
      Nonempty ((T.normalizedParabolicInduced B (T.normalizedJacquet B ρ)).Equiv
        (smoothInduced (B.parabolic F.Carrier) (Representation.trivial ℂ (B.parabolic F.Carrier) ℂ)))

/-- The coinvariant quotient of a trivial action retains the full line.
The two normalizing scalars cancel on every parabolic element. -/
theorem normalizedInductionJacquetTrivial : NormalizedInductionJacquetTrivialStatement.{u, v} := by
  intro p _ F T n B
  let := T.topology
  let := T.generalLinearTopologicalGroup n
  intro V _ _ ρ hρ hfin
  let P := B.parabolic F.Carrier
  let σ := twist (T.parabolicHalfModulus B) ((T.normalizedJacquet B ρ).comp (B.leviProjection F.Carrier))
  have hσ (g : P) (x : B.JacquetModule ρ) : σ g x = x := by
    obtain ⟨y, rfl⟩ := B.jacquetMk_surjective ρ x
    let l := B.leviProjection F.Carrier g
    change (T.leviHalfModulus B l) •
        T.normalizedJacquet B ρ l (B.jacquetMk ρ y) = B.jacquetMk ρ y
    rw [T.normalizedJacquet_mk_eq_inv_halfModulus, hρ, smul_smul, mul_inv_cancel, one_smul]
  let e₀ : B.JacquetModule ρ ≃ₗ[ℂ] V :=
    Submodule.quotEquivOfEqBot _ (parabolicJacquetRelations_eq_bot B ρ hρ)
  let e : B.JacquetModule ρ ≃ₗ[ℂ] ℂ :=
    e₀.trans (Module.nonempty_linearEquiv_of_finrank_eq_one hfin).some.symm
  let eσ : σ.Equiv (Representation.trivial ℂ P ℂ) := {
    toLinearMap := e.toLinearMap
    invFun := e.symm
    left_inv := e.symm_apply_apply
    right_inv := e.apply_symm_apply
    isIntertwining' := fun g => by
      apply LinearMap.ext
      intro x
      change e (σ g x) = e x
      rw [hσ] }
  exact ⟨smoothInducedEquiv P eσ⟩

end Langlands.BaseChange
