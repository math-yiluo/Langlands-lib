import Langlands.BaseChange.KappaNormalizedJacquetLocalCharacter
import Langlands.BaseChange.CyclicInductionLeviLiftStatement
import Langlands.Representation.Parabolic.LocalFieldFlattenedJacquetEquivalenceProof

/-! # Determinant-twist operators under normalized Jacquet restriction in stages -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear Geometric Langlands.Parabolic Langlands.JacquetLanglands
open scoped NNReal

universe u uV

variable {F : Type u} [Field F] {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
  (κ : Fˣ →* Circle)

private theorem refinedUnipotent_le_leviCharacterKernel :
    refinedUnipotent F B S ≤ ((kappaDeterminantCharacter κ n).comp (B.leviEmbedding F)).ker := by
  intro u hu
  have hmem : B.leviEmbedding F u ∈ composedUnipotent F B S :=
    (preimageSection F B (refinedUnipotent F B S) ⟨u, hu⟩).property
  rw [flattenedUnipotentComparison F n B S] at hmem
  change (Circle.toUnits.comp κ) (determinant (B.leviEmbedding F u)) = 1
  rw [(B.flatten S).determinant_eq_one_of_mem_unipotentSubgroup hmem, map_one]

section RefinedEndomorphism

variable {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {τ : Representation ℂ (B.Levi F) V} {A : Module.End ℂ V}
  (hA : ∀ m : B.Levi F, τ m ∘ₗ A =
    (leviKappaCharacter κ B m : ℂ) • (A ∘ₗ τ m))

/-- The determinant operator on the coinvariants for a refinement within a block Levi. -/
def kappaRefinedJacquetEnd : Module.End ℂ (RefinedJacquetModule B S τ) :=
  kappaJacquetEnd τ ((kappaDeterminantCharacter κ n).comp (B.leviEmbedding F)) A hA
    (refinedUnipotent F B S) (refinedUnipotent_le_leviCharacterKernel B S κ)

@[simp]
theorem kappaRefinedJacquetEnd_mk (v : V) :
    kappaRefinedJacquetEnd B S κ hA (refinedJacquetMk B S τ v) =
      refinedJacquetMk B S τ (A v) := rfl

/-- The refined Jacquet operator has the restricted determinant covariance
for an action normalized with any positive modulus. -/
theorem kappaRefinedJacquetEnd_covariance (δ : refinedLevi F B S →* ℝ≥0ˣ)
    (m : refinedLevi F B S) :
    normalizedRefinedJacquetOf B S δ τ m ∘ₗ kappaRefinedJacquetEnd B S κ hA =
      (leviKappaCharacter κ B m.val : ℂ) •
        (kappaRefinedJacquetEnd B S κ hA ∘ₗ normalizedRefinedJacquetOf B S δ τ m) := by
  apply LinearMap.ext
  intro x
  obtain ⟨v, rfl⟩ := Jacquet.mk_surjective τ (refinedUnipotent F B S) x
  change normalizedRefinedJacquetOf B S δ τ m
      (kappaRefinedJacquetEnd B S κ hA (refinedJacquetMk B S τ v)) =
    (leviKappaCharacter κ B m.val : ℂ) •
      kappaRefinedJacquetEnd B S κ hA
        (normalizedRefinedJacquetOf B S δ τ m (refinedJacquetMk B S τ v))
  simp only [kappaRefinedJacquetEnd_mk, normalizedRefinedJacquetOf_mk, map_smul]
  have he := LinearMap.congr_fun (hA m.val) v
  change τ m.val (A v) = (leviKappaCharacter κ B m.val : ℂ) • A (τ m.val v) at he
  rw [he, map_smul, smul_comm]

end RefinedEndomorphism

section Stages

variable (T : LocalFieldData F) {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GeneralLinear n F) V} {A : Module.End ℂ V}
  (hA : IsKappaIntertwiner κ ρ A)

local notation "ρB" => LocalFieldData.normalizedJacquet T B ρ
local notation "AB" => kappaNormalizedJacquetEnd B hA
local notation "Aiter" => kappaRefinedJacquetEnd B S κ
  (kappaNormalizedJacquetEnd_covariance B hA (LocalFieldData.leviModulus T B))

/-- The normalized Jacquet equivalence for a block refinement identifies the
determinant operators and preserves the classes of original vectors. -/
def KappaNormalizedJacquetStagesStatement : Prop :=
  ∃ e : (T.normalizedJacquet (B.flatten S) ρ).Equiv
      ((T.normalizedRefinedJacquet B S ρB).comp (flattenedLeviEquiv F B S).toMonoidHom),
    (∀ v, e ((B.flatten S).jacquetMk ρ v) = refinedJacquetMk B S ρB (B.jacquetMk ρ v)) ∧
      e.toLinearEquiv.conj (kappaNormalizedJacquetEnd (B.flatten S) hA) = Aiter

set_option maxHeartbeats 800000 in
theorem kappaNormalizedJacquetStages :
    KappaNormalizedJacquetStagesStatement B S κ T hA := by
  obtain ⟨⟨e, he⟩⟩ :=
    AllField.Parabolic.localFieldFlattenedJacquetEquivalence F T n B S V ρ
  refine ⟨e, he, LinearMap.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := e.toLinearEquiv.surjective x
  obtain ⟨v, rfl⟩ := (B.flatten S).jacquetMk_surjective ρ y
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  change e (kappaNormalizedJacquetEnd (B.flatten S) hA ((B.flatten S).jacquetMk ρ v)) =
    Aiter (e ((B.flatten S).jacquetMk ρ v))
  rw [kappaNormalizedJacquetEnd_mk, he, he]
  have hB := congrArg (refinedJacquetMk B S ρB) (kappaNormalizedJacquetEnd_mk B hA v).symm
  have hS := (kappaRefinedJacquetEnd_mk B S κ
    (kappaNormalizedJacquetEnd_covariance B hA (LocalFieldData.leviModulus T B))
    (B.jacquetMk ρ v)).symm
  exact hB.trans hS

end Stages

end Langlands.BaseChange
