import Langlands.Endoscopy.Truncation.PinnedReversal
import Langlands.GroupScheme.Rational.LanglandsInvariantForm

/-! # Negated reversal of relative GL coroots, weights and hatted cones -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped Classical

namespace Langlands.Endoscopy.Truncation

open GroupScheme GroupScheme.GeneralLinear GroupScheme.RealTorusSpace
open ArthurRelative Aubert.General.RationalPointFamily.GL

universe u

section

variable (F : Type u) [Field F] (n : ℕ)

local notation "𝔻" => splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
local notation "iD" => diagonalTorus (Fin n) (CommRingCat.of F)
local notation "ν" => upperCocharacter F n
local notation "hG" => isConnectedReductive_generalLinear F (Fin n)
local notation "hi" => isMaximalSplitTorus_diagonalTorus (n := Fin n) F
local notation "θ" => reverseCharacter F n
local notation "σ" => reverseParameter F n

variable (D : RelativeRootReflectionData (diagonalTorus (Fin n) (CommRingCat.of F)))

/-- Negated reversal carries a real coroot to the coroot of the transformed root,
for any choice of integral reflection data. -/
theorem reverseParameter_realCoroot (α β : relativeRoots iD) (hβ : β.val = θ α.val) :
    σ (D.realCoroot α) = D.realCoroot β := by
  obtain ⟨B, hB⟩ := exists_isWeylInvariantInnerProduct hG hi
  have hθ (χ ψ : characterLattice 𝔻) :
      B ((1 : ℝ) ⊗ₜ[ℤ] θ χ) ((1 : ℝ) ⊗ₜ[ℤ] θ ψ) =
        B ((1 : ℝ) ⊗ₜ[ℤ] χ) ((1 : ℝ) ⊗ₜ[ℤ] ψ) := by
    have h := hB.2.2 (QuotientGroup.mk (permNormalizer F Fin.revPerm))
      ((1 : ℝ) ⊗ₜ[ℤ] χ) ((1 : ℝ) ⊗ₜ[ℤ] ψ)
    simp only [relativeWeylFullRealAction_tmul, relativeWeylLatticeAction_mk,
      weylAction_permNormalizer] at h
    simp only [reverseCharacter, LinearEquiv.trans_apply, LinearEquiv.neg_apply,
      TensorProduct.tmul_neg, map_neg, LinearMap.neg_apply, neg_neg]
    exact h
  apply parameter_ext
  intro χ
  obtain ⟨ψ, rfl⟩ := (θ).surjective χ
  rw [eval_reverseParameter, eval_eq_pair, eval_eq_pair, RelativeRootReflectionData.realCoroot,
    RelativeRootReflectionData.realCoroot, D.coroot_formula iD B hB α,
    D.coroot_formula iD B hB β, hβ, hθ, hθ]

private theorem image_subset_simple {J : Set (characterLattice 𝔻)}
    (hJ : J ⊆ simpleRelativeRoots iD ν) : θ '' J ⊆ simpleRelativeRoots iD ν := by
  rw [← reverseCharacter_simpleRelativeRoots F n]
  exact Set.image_mono hJ

/-- A relative fundamental weight pulled back by negated reversal is the original
weight, including on the common kernel of the roots. -/
theorem weight_reverseParameter_of_subset {J : Set (characterLattice 𝔻)}
    (hJ : J ⊆ simpleRelativeRoots iD ν) {α : characterLattice 𝔻} (hα : α ∈ J) (H : V 𝔻) :
    weight hG hi ν D (θ '' J) (θ α) (σ H) = weight hG hi ν D J α H := by
  have hν := upperCocharacter_generic F n
  have hθJ := image_subset_simple F n hJ
  have hspan : Submodule.span ℝ (D.realCorootsOf J ∪ (aSpace 𝔻 J : Set (V 𝔻))) = ⊤ := by
    rw [Submodule.span_union, Submodule.span_eq]
    exact (isCompl_corootSubspace_aSpace hG hi hν D hJ).sup_eq_top
  suffices (weight hG hi ν D (θ '' J) (θ α)).comp (σ).toLinearMap = weight hG hi ν D J α from
    DFunLike.congr_fun this H
  apply LinearMap.ext_on hspan
  intro x hx
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe]
  rcases hx with ⟨β, hβ, rfl⟩ | hx
  · have hβ' : θ β.val ∈ θ '' J := Set.mem_image_of_mem _ hβ
    let γ : relativeRoots iD := ⟨θ β.val, simpleRelativeRoots_subset_relativeRoots iD ν (hθJ hβ')⟩
    rw [reverseParameter_realCoroot F n D β γ rfl,
      weight_coroot hG hi D hν hθJ (Set.mem_image_of_mem _ hα) γ hβ',
      weight_coroot hG hi D hν hJ hα β hβ]
    simp only [γ, EmbeddingLike.apply_eq_iff_eq]
  · have hx' : σ x ∈ rootAnnihilator 𝔻 (θ '' J) := by
      rw [mem_rootAnnihilator, Set.forall_mem_image]
      intro β hβ
      rw [eval_reverseParameter]
      exact (mem_rootAnnihilator J x).mp hx β hβ
    rw [weight_eq_zero_of_mem_rootAnnihilator hG hi ν D _ _ hx',
      weight_eq_zero_of_mem_rootAnnihilator hG hi ν D _ _ hx]

end

/-- Simultaneous transport of relative weights and hatted cones for all nested
standard parabolics of the upper chamber. -/
theorem pinnedCone : PinnedConeStatement.{u} := by
  intro F _ n D
  let hG := isConnectedReductive_generalLinear F (Fin n)
  let hi := isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  let θ := reverseCharacter F n
  dsimp only
  intro J hJ
  have hw := fun α hα => weight_reverseParameter_of_subset F n D hJ (α := α) hα
  refine ⟨hw, ?_⟩
  intro I _ H T
  rw [← map_sub, tauHat_eq hG hi D _ (image_subset_simple F n hJ), tauHat_eq hG hi D I hJ]
  refine if_congr ?_ rfl rfl
  rw [← Set.image_sdiff θ.injective, Set.forall_mem_image]
  constructor
  · intro h α hα
    rw [← hw α hα.1]
    exact h hα
  · intro h α hα
    rw [hw α hα.1]
    exact h α hα

end Langlands.Endoscopy.Truncation
