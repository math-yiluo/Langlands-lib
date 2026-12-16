import Langlands.AlgebraicGeometry.CurveDivisorRestriction

/-! # Proof of surjective restriction to an effective divisor on a curve -/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.Scheme

namespace Langlands.AlgebraicGeometry.CurveDivisorRestriction

theorem surjective_of_vanishing : SurjectiveOfVanishingStatement.{u} := by
  intro X _ hX A M f hA
  have h₂ (F : X.Modules) : Subsingleton (F.H 2) :=
    Modules.subsingleton_H_of_topologicalKrullDim_lt F
      (lt_of_le_of_lt hX (by exact_mod_cast (by norm_num : (1 : ℕ) < 2)))
  let S₁ := ShortComplex.mk (kernel.ι (Abelian.factorThruImage f))
    (Abelian.factorThruImage f) (kernel.condition _)
  have hS₁ : S₁.ShortExact := .mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  let S₂ := ShortComplex.mk (kernel.ι (cokernel.π f)) (cokernel.π f) (kernel.condition _)
  have hS₂ : S₂.ShortExact := .mk' (ShortComplex.exact_kernel _) inferInstance inferInstance
  have hI : Subsingleton (S₂.X₁.H 1) := by
    refine ⟨fun a b ↦ ?_⟩
    have ha : a ∈ (Modules.H.δ hS₁ 1).ker := Subsingleton.elim _ _
    have hb : b ∈ (Modules.H.δ hS₁ 1).ker := Subsingleton.elim _ _
    rw [Modules.H.ker_δ_eq_range_map_g] at ha hb
    obtain ⟨y, rfl⟩ := ha
    obtain ⟨y', rfl⟩ := hb
    rw [Subsingleton.elim y y']
  intro z
  have hz : z ∈ (Modules.H.δ hS₂ 0).ker := Subsingleton.elim _ _
  rw [Modules.H.ker_δ_eq_range_map_g] at hz
  exact hz

/-- The ideal sheaf of an effective divisor `E` has degree `-deg E`. -/
theorem degree_toModules {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of k))] [IsProper (X ↘ Spec (.of k))]
    {J : X.IdealSheafData} (hJ : J.IsInvertible) :
    J.toModules.degree k = -((J.subschemeι ≫ X ↘ Spec (.of k)).finrankΓ : ℤ) := by
  have := hJ.isInvertible_toModules
  have h₁ := Modules.degree_dual (k := k) J.toModules
  have h₂ := hJ.degree_dual_toModules (k := k)
  omega

theorem surjective : SurjectiveStatement.{u} := by
  intro k _ X _ _ _ _ J hJ M _ hdeg
  have := hJ.isInvertible_toModules
  let S := ShortComplex.mk (J.toModulesι ▷ M) (cokernel.π _) (cokernel.condition _)
  have hS : S.ShortExact := .mk' (ShortComplex.exact_cokernel _)
    (Modules.mono_whiskerRight J.toModulesι M) inferInstance
  have hd : 2 * (arithmeticGenus k X : ℤ) - 1 ≤ (J.toModules ⊗ M).degree k := by
    rw [Modules.degree_tensorObj, degree_toModules hJ]
    omega
  have h₀ := Modules.finrankH_one_eq_zero_of_degree (k := k) (J.toModules ⊗ M) hd
  have h₁ : Subsingleton (S.X₁.H 1) :=
    (Module.finrank_zero_iff (R := k)).mp h₀
  intro z
  have hz : z ∈ (Modules.H.δ hS 0).ker := Subsingleton.elim _ _
  rw [Modules.H.ker_δ_eq_range_map_g] at hz
  obtain ⟨y, hy⟩ := hz
  refine ⟨Modules.H.map (λ_ M).hom 0 y, ?_⟩
  rw [← Modules.H.map_comp_apply, Iso.hom_inv_id_assoc]
  exact hy

end Langlands.AlgebraicGeometry.CurveDivisorRestriction
