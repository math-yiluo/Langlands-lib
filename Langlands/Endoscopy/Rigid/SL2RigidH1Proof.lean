import Langlands.Endoscopy.Rigid.SL2Statement
import Langlands.Endoscopy.Rigid.SL2RigidExistence
import Langlands.Endoscopy.Rigid.SL2RigidUniqueness
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof

/-! # Proof: rigid inner twists of `SL₂` over `p`-adic fields -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.SL2

open ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

section Restriction

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K] {W : UExtension F K}

/-- The trivial rigid cocycle restricts trivially to `u`. -/
theorem restrictCocycle_trivial :
    restrictCocycle W (trivialRigidCocycle W (Matrix.SpecialLinearGroup (Fin 2) K) center) = 1 :=
  MonoidHom.ext fun _ => rfl

/-- A rigid cocycle in the trivial class restricts trivially to `u`: if `z(w) = a w(a)⁻¹`, then
`z(x) = a a⁻¹ = 1` for `x ∈ u`, which acts trivially on `SL₂(K)`. -/
theorem restrictCocycle_eq_one_of_mk_eq_trivial
    {z : RigidCocycle W (Matrix.SpecialLinearGroup (Fin 2) K) center}
    (h : RigidH1.mk W z = RigidH1.mk W (trivialRigidCocycle W (Matrix.SpecialLinearGroup (Fin 2) K) center)) :
    restrictCocycle W z = 1 := by
  obtain ⟨a, ha⟩ := Quotient.exact h
  refine MonoidHom.ext fun x => ?_
  have h1 : (1 : Matrix.SpecialLinearGroup (Fin 2) K) = a⁻¹ * z.val.val (W.incl x) * W.incl x • a :=
    ha (W.incl x)
  rw [W.smul_def, W.proj_incl, one_smul] at h1
  rw [restrictCocycle_apply, MonoidHom.one_apply]
  calc z.val.val (W.incl x) = a * (a⁻¹ * z.val.val (W.incl x) * a) * a⁻¹ := by group
    _ = 1 := by rw [← h1, mul_one, mul_inv_cancel]

end Restriction

/-- **Rigid inner twists of `SL₂` over a `p`-adic field.** `H¹(u → W, μ₂ → SL₂)` has exactly two
elements, and a class is non-trivial exactly when every non-zero matrix fixed by the twisted
action is invertible. -/
theorem sl2RigidH1 : SL2RigidH1Statement.{u} := by
  intro F K _ _ _ _ _ _ _ _ W hW
  have hinv : IsLocalInvariant F K (Local.invariant F K) :=
    IsLocalInvariant.nonarchimedean _ _ inferInstance inferInstance
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  obtain ⟨z₀, hz₀⟩ := exists_restrictCocycle_ne_one hinv W hW
  have hclass : ∀ z : RigidCocycle W (Matrix.SpecialLinearGroup (Fin 2) K) center,
      RigidH1.mk W z = RigidH1.mk W (trivialRigidCocycle W _ center) ∨
        RigidH1.mk W z = RigidH1.mk W z₀ := by
    intro z
    by_cases hz : restrictCocycle W z = 1
    · exact Or.inl (rigidH1_mk_eq_of_restrictCocycle_eq z _
        (hz.trans restrictCocycle_trivial.symm))
    · exact Or.inr (rigidH1_mk_eq_of_restrictCocycle_eq z z₀
        (restrictCocycle_eq_of_ne_one W (levelProjSurjective F K) hz hz₀))
  have hne : RigidH1.mk W (trivialRigidCocycle W (Matrix.SpecialLinearGroup (Fin 2) K) center) ≠
      RigidH1.mk W z₀ := fun h => hz₀ (restrictCocycle_eq_one_of_mk_eq_trivial h.symm)
  refine ⟨Nat.card_eq_two_iff.mpr ⟨_, _, hne, Set.eq_univ_of_forall fun q => ?_⟩, fun z => ?_⟩
  · obtain ⟨z, rfl⟩ := Quotient.exists_rep q
    rcases hclass z with h | h
    · exact Or.inl h
    · exact Or.inr h
  · constructor
    · intro hz X hX hX0
      by_contra hdet
      exact hz (rigidH1_mk_eq_trivial_of_singular hinv hW z hX hX0
        (by rwa [isUnit_iff_ne_zero, not_not] at hdet))
    · intro hall heq
      obtain ⟨X, hX, hX0, hdet⟩ := exists_singular_of_rigidH1_mk_eq_trivial heq
      have hu := hall X hX hX0
      rw [hdet] at hu
      exact not_isUnit_zero hu

end Langlands.Endoscopy.Rigid.SL2
