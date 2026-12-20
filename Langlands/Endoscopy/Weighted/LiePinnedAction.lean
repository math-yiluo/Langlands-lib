import Langlands.Endoscopy.Weighted.DiagramLieParameter
import Langlands.Endoscopy.Weighted.LieSplittingChart

/-! # The finite Galois action of a pinned torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramPinned

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open Nonstandard LieTorusTwist GaloisPointComparison
open scoped _root_.CategoryTheory.MonObj

variable {F L K : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]
  [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K] [IsGalois F K]
  (M : DiagramPinned F K)
  (hL : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F L)).obj M.pin.torus).toGrp)

/-- Restriction to the splitting field is onto. -/
theorem restriction_surjective (F L K : Type) [Field F] [Field L] [Algebra F L] [IsGalois F L]
    [Field K] [Algebra F K] [Algebra L K] [IsScalarTower F L K] [IsGalois F K] :
    Function.Surjective (galoisMap F L K) := AlgEquiv.restrictNormalHom_surjective K

omit [IsGalois F K] in
include hL in
private theorem ker_le : (galoisMap F L K).ker ≤ M.pin.galoisAction.ker := by
  intro τ hτ
  have e : galoisMap F L K τ⁻¹ = 1 := by rw [map_inv, MonoidHom.mem_ker.mp hτ, inv_one]
  apply MonoidHom.mem_ker.mpr
  apply RootPairing.Equiv.coweightHom_injective M.pin.rootDatum
  apply MulOpposite.unop_injective
  apply LinearEquiv.ext
  intro y
  change cocharacterLattice.galoisRepresentation F K M.pin.torus τ⁻¹ y = y
  obtain ⟨z, rfl⟩ := (cocharacterLattice.towerExtension_bijective F L K M.pin.torus hL).surjective y
  have h := cocharacterLattice.towerExtension_galois F L K M.pin.torus hL
    (galoisMap F L K τ⁻¹) τ⁻¹ (fun a => ((τ⁻¹).restrictNormal_commutes L a).symm) z
  rw [e, map_one] at h
  exact h.symm

/-- The actual Galois action on the geometric datum, factored through a splitting field. -/
def finiteAction : (L ≃ₐ[F] L) →* M.pin.toSplitPinning.rootDatum.Aut :=
  (galoisMap F L K).liftOfRightInverseAux _
    (Function.rightInverse_surjInv (restriction_surjective F L K)) M.pin.galoisAction (M.ker_le hL)

theorem finiteAction_restrict (τ : K ≃ₐ[F] K) :
    M.finiteAction hL (galoisMap F L K τ) = M.pin.galoisAction τ :=
  MonoidHom.liftOfRightInverseAux_comp_apply _ _ _ _ _ _

/-- The geometric torus action alongside its correction to the chosen base. -/
def twist : LieTorusTwist M.datum (L ≃ₐ[F] L) where
  pin := M.pin.toSplitPinning.basedRootDatumAut.subtype.comp
    (M.pin.toSplitPinning.basedRootDatumProjection.comp (M.finiteAction hL))
  torus := M.finiteAction hL
  weyl σ := by
    obtain ⟨τ, rfl⟩ := restriction_surjective F L K σ
    obtain ⟨w, hw⟩ := M.pin.exists_weyl_mul_galoisAction_eq_starAction τ
    change ∃ v : M.pin.toSplitPinning.rootDatum.weylGroup, M.finiteAction hL (galoisMap F L K τ) =
      v.val * (M.pin.toSplitPinning.basedRootDatumProjection
        (M.finiteAction hL (galoisMap F L K τ))).val
    rw [finiteAction_restrict]
    exact ⟨w⁻¹, eq_inv_mul_iff_mul_eq.mpr hw⟩

theorem twist_pin (τ : K ≃ₐ[F] K) : (M.twist hL).pin (galoisMap F L K τ) = (pinningStar M.pin τ).val := by
  exact congrArg (fun a => (M.pin.toSplitPinning.basedRootDatumProjection a).val)
    (M.finiteAction_restrict hL τ)

theorem twist_weights (τ : K ≃ₐ[F] K) (χ : M.datum.X) :
    characterLattice.galoisRepresentation F K M.pin.torus τ χ =
      (M.twist hL).weights (galoisMap F L K τ) χ := by
  change _ = (M.finiteAction hL (galoisMap F L K τ)).weightMap χ
  rw [finiteAction_restrict]
  rfl

theorem twist_pinned_weights (hb : ∀ τ, M.pin.galoisAction τ ∈ M.pin.toSplitPinning.basedRootDatumAut)
    (τ : K ≃ₐ[F] K) (χ : M.datum.X) :
    characterLattice.galoisRepresentation F K M.pin.torus τ χ =
      ((M.twist hL).pin (galoisMap F L K τ)).weightMap χ := by
  rw [twist_pin]
  change _ = (M.pin.starAction τ).val.weightMap χ
  rw [M.pin.starAction_eq_galoisAction τ (hb τ)]
  rfl

end Langlands.Endoscopy.Weighted.DiagramPinned
