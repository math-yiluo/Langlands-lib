import Langlands.Stabilization.Elliptic.QuasiSplitRealization.PolynomialCurve
import Langlands.Stabilization.Elliptic.QuasiSplitRealization.TorusDiagonal
import Langlands.Stabilization.Elliptic.DualModel.Compare

/-! # Intrinsic comparisons for the dual torus maps -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy Langlands.Endoscopy.Nonstandard Langlands.Ngo
open Langlands.Endoscopy.LocalDuality
open Langlands.GroupScheme Langlands.GroupScheme.AlgebraicFundamentalGroup
open Langlands.Stabilization.Elliptic.DualModelConstruction

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

variable {F : Type} [Field F] [NumberField F] {H : GroupScheme (Spec (CommRingCat.of F))}
    (hH : IsConnectedReductive H) [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    (a₀ a : Choice F H)

local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- The pinned action on complex points associated with the star action. -/
def pointAction : Γ →* MulAut (rationalPoints (complexDual (baseDatum hH a₀))) :=
  (dualPointAction (baseDatum hH a₀)).comp (star hH a₀)

theorem pointEmbed_centralizer :
    Subgroup.centralizer ((pointEmbed hH a₀ a).range : Set _) = (pointEmbed hH a₀ a).range := by
  apply le_antisymm
  · intro x hx
    have hr : rep (baseDatum hH a₀) (outerIncl hH a₀) x ∈ (embed hH a₀ a).range := by
      rw [← embed_centralizer, theLGroup_dual]
      refine ⟨⟨x, rfl⟩, ?_⟩
      rintro _ ⟨z, rfl⟩
      have hz := hx (pointEmbed hH a₀ a z) ⟨z, rfl⟩
      have h := congrArg (rep (baseDatum hH a₀) (outerIncl hH a₀)) hz
      rw [map_mul, map_mul] at h
      exact h
    obtain ⟨z, hz⟩ := hr
    exact ⟨z, rep_injective _ (outerIncl hH a₀) hz⟩
  · rintro _ ⟨z, rfl⟩ _ ⟨w, rfl⟩
    rw [← map_mul, ← map_mul]
    exact congrArg (pointEmbed hH a₀ a) (mul_comm w z)

/-- Geometric comparisons are precisely those induced by conjugation on complex points. -/
theorem pointEmbed_compare (b : Choice F H)
    (e : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj a.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj b.torus) :
    (∃ g, a.IsConjugationComparison K b g e) ↔
      ∃ x : rationalPoints (complexDual (baseDatum hH a₀)), ∀ z,
        x * pointEmbed hH a₀ b z * x⁻¹ = pointEmbed hH a₀ a (dualPullback a b e.hom z) := by
  rw [embed_compare hH a₀, theLGroup_dual]
  constructor
  · rintro ⟨_, ⟨x, rfl⟩, hx⟩
    refine ⟨x, fun z => rep_injective _ (outerIncl hH a₀) ?_⟩
    rw [map_mul, map_mul, map_inv]
    exact hx z
  · rintro ⟨x, hx⟩
    refine ⟨_, ⟨x, rfl⟩, fun z => ?_⟩
    have h := congrArg (rep (baseDatum hH a₀) (outerIncl hH a₀)) (hx z)
    rw [map_mul, map_mul, map_inv] at h
    exact h

/-- The intrinsic weights are precisely the geometric coroots. -/
theorem pointEmbed_coroots :
    Set.range (pin hH a).rootDatum.coroot = {x | IsPointRoot a (pointEmbed hH a₀ a) x} := by
  rw [embed_coroots hH a₀]
  ext x
  exact isDualRoot_iff a (pointEmbed hH a₀ a) (theLGroup hH a₀)
    (bigRep (baseDatum hH a₀) (outerIncl hH a₀)) (isClosedSubgroup_bigRep _ _)
    (theLGroup_dual hH a₀).symm x

/-- Individual inner corrections to the pinned action give the Galois action on a torus. -/
theorem pointEmbed_galois (σ : Γ) :
    ∃ x : rationalPoints (complexDual (baseDatum hH a₀)), ∀ z,
      x * pointAction hH a₀ σ (pointEmbed hH a₀ a z) * x⁻¹ =
        pointEmbed hH a₀ a (z.comp (torusAction a σ⁻¹).toAddMonoidHom.toMultiplicative) := by
  obtain ⟨g, hg, h⟩ := embed_galois hH a₀ a σ
  obtain ⟨x, hx⟩ := (mem_lgroupCarrier (baseDatum hH a₀) (outerIncl hH a₀)
    (outerProj hH a₀) g σ).mp hg
  refine ⟨x, fun z => rep_injective _ (outerIncl hH a₀) ?_⟩
  have he := h z
  rw [← eq_mul_inv_iff_mul_eq.mp hx, conj_mul_conj, embed_apply, blockShift_conj] at he
  rw [map_mul, map_mul, map_inv]
  exact he

end Langlands.Stabilization.Elliptic.QuasiSplitRealization
