import Langlands.Algebra.RankOneMatrixPositiveCoinvariants
import Langlands.Shimura.Unitary.HarrisRankOneGeneration
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-! # Finite-dimensional nonzero positive coinvariants for the Harris matrix pair -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Algebra.RankOneMatrix
open Langlands.Algebra.UniversalEnveloping
open Langlands.Algebra.LieEnvelopingEquiv (enveloping enveloping_generator)
open Langlands.Archimedean (IsIrreducibleLieRepresentation)
open UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I V : Type*} [DecidableEq I] [AddCommGroup V] [Module ℂ V] (d : I) (r : ℕ)
local notation "a" => (0 : Fin (r + 2))
local notation "b" => Fin.last (r + 1)
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "N" => harrisWittPositive d r
local notation "U" => UniversalEnvelopingAlgebra ℂ

/-- The positive Witt algebra maps isomorphically to the positive algebra of the
Harris pair. -/
def harrisWittPositiveEquiv : positive a b ≃ₗ⁅ℂ⁆ N :=
  (positive a b).equivMapOfInjective (harrisWittLie d r) (harrisWittLie_injective d r)

theorem harrisWittPositiveEquiv_coe (X : positive a b) :
    (harrisWittPositiveEquiv d r X : 𝔤) = harrisWittLie d r X := rfl

variable (π : HarrisLieAlgebra (r + 2) I →ₗ⁅ℂ⁆ Module.End ℂ V)

/-- The coinvariant space for the positive Witt Lie algebra inside the Harris pair. -/
abbrev harrisWittCoinvariants := V ⧸ lieActionSpan (π.comp (N).incl)

private theorem moduleFinite_untwisted
    (hfin : letI := representationModule (π.comp (N).incl)
      Module.Finite (U N) V) :
    letI := representationModule ((π.comp (harrisWittLie d r)).comp (positive a b).incl)
    Module.Finite (U (positive a b)) V := by
  let e := harrisWittPositiveEquiv d r
  let A := enveloping e
  let πN := π.comp (N).incl
  let πW := (π.comp (harrisWittLie d r)).comp (positive a b).incl
  let _ := representationModule πN
  let _ := representationModule πW
  let _ : Module.Finite (U N) V := hfin
  have hψ : (lift ℂ πN).comp A.toAlgHom = lift ℂ πW := by
    apply UniversalEnvelopingAlgebra.hom_ext
    ext X v
    simp only [LieHom.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom,
      A, enveloping_generator, lift_ι_apply]
    exact congrArg (fun Z : 𝔤 => π Z v) (harrisWittPositiveEquiv_coe d r X)
  let f : V →ₛₗ[A.symm.toRingHom] V :=
    { toFun := id
      map_add' := fun _ _ => rfl
      map_smul' := by
        intro u v
        change lift ℂ πN u v = lift ℂ πW (A.symm u) v
        rw [← hψ, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, A.apply_symm_apply] }
  exact Module.Finite.of_surjective f Function.surjective_id

variable [Fintype I] {ρ : Representation ℂ (harrisKInfinity (r + 2) I d) V}

private theorem harrisKAlgebra_hasEigenvalue [Nontrivial V]
    (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (X : harrisKAlgebra (r + 2) I d) :
    ∃ χ : ℂ, (π (X : 𝔤)).HasEigenvalue χ := by
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let S := FiniteVectors.orbitSubrepresentation ρ v
  let F := S.toSubmodule
  let _ : FiniteDimensional ℂ F := hgk.1 v
  have hvF : v ∈ F := FiniteVectors.self_mem_orbitSpan ρ v
  let _ : Nontrivial F := ⟨⟨⟨v, hvF⟩, 0, fun he => hv (congrArg Subtype.val he)⟩⟩
  have hF (y : V) (hy : y ∈ F) : π (X : 𝔤) y ∈ F := by
    let T := F.comap ((LinearMap.applyₗ (R := ℂ) y).comp π.toLinearMap)
    have hT : (harrisPair (r + 2) I d).kAlgebra.toSubmodule ≤ T := by
      rw [← (harrisPair_isCompatible (n := r + 2) (I := I) (d := d)).span_tangent, Submodule.span_le]
      rintro Y ⟨γ, hγ⟩
      change π Y y ∈ F
      rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
      intro ℓ hℓ
      have hd := hgk.2.2.1 γ Y hγ y ℓ
      have hf : (fun t => ℓ (ρ (γ t) y)) = fun _ => 0 :=
        funext fun t => (Submodule.mem_dualAnnihilator ℓ).mp hℓ _
          (S.apply_mem_toSubmodule (γ t) hy)
      rw [hf] at hd
      exact hd.unique (hasDerivAt_const 0 0)
    exact hT X.2
  let D : Module.End ℂ F := (π (X : 𝔤)).restrict hF
  obtain ⟨χ, hχ⟩ := Module.End.exists_eigenvalue D
  obtain ⟨w, hw⟩ := hχ.exists_hasEigenvector
  refine ⟨χ, ?_⟩
  have hwχ : (w : V) ∈ (π (X : 𝔤)).eigenspace χ := by
    rw [Module.End.mem_eigenspace_iff]
    exact congrArg Subtype.val hw.apply_eq_smul
  intro hbot
  exact hw.2 (Subtype.ext ((Submodule.mem_bot ℂ).mp (hbot ▸ hwχ)))

/-- An irreducible Harris matrix module with scalar distinguished Casimir action has a
nonzero, finite-dimensional positive Lie coinvariant space. -/
theorem harrisWittCoinvariants_finite_nontrivial
    (hgk : (harrisPair (r + 2) I d).IsGKModule ρ π)
    (hirr : IsIrreducibleLieRepresentation π) (c : ℂ)
    (hc : lift ℂ π (harrisWittCasimir d r) = c • 1) :
    Module.Finite ℂ (harrisWittCoinvariants d r π) ∧ Nontrivial (harrisWittCoinvariants d r π) := by
  have hf := harrisWitt_moduleFinite d r hgk hirr c hc
  refine ⟨finite_lieCoinvariants (π.comp (N).incl) hf, ?_⟩
  let _ := hirr.1
  let πW := π.comp (harrisWittLie d r)
  have hfW := moduleFinite_untwisted d r π hf
  have hab := harrisWitt_indices_ne r
  obtain ⟨t, ht⟩ := exists_linearIndependent_middleValues a b
  have hD : harrisWittLie d r (middleDiagonal a b t) ∈ harrisKAlgebra (r + 2) I d :=
    (harrisWittLie_mem_kAlgebra d r _).mpr (middleDiagonal_mem_compact t)
  obtain ⟨χ, hχ⟩ := harrisKAlgebra_hasEigenvalue d r π hgk ⟨_, hD⟩
  have hz : centralRootImage hab πW ≠ ⊤ := centralRootImage_ne_top hab πW t ht χ hχ hfW
  have hn := positiveCoinvariants_ne_zero_of_central hab πW hz hfW
  let e := harrisWittPositiveEquiv d r
  have hspan : lieActionSpan (πW.comp (positive a b).incl) = lieActionSpan (π.comp (N).incl) := by
    unfold lieActionSpan
    apply le_antisymm
    · apply iSup_le
      intro X
      exact le_iSup_of_le (e X) (by rfl)
    · apply iSup_le
      intro Y
      obtain ⟨X, rfl⟩ := e.surjective Y
      exact le_iSup_of_le X (by rfl)
  exact Submodule.Quotient.nontrivial_iff.mpr (hspan ▸ hn)

end Langlands.Shimura
