import Langlands.Endoscopy.Weighted.PinnedCellCorrection
import Langlands.Endoscopy.TransferFactor.Invariant
import Langlands.GroupScheme.Derived.DynamicRootContainment
import Langlands.GroupScheme.Derived.AnnihilationCommutativeProof
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # Pinned corrections with a diagonalizer in the simply connected cover -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GeometricLie Ngo
open Nonstandard LocalGalois.Separable KostantTransition
open scoped ValuativeRel CategoryTheory.MonObj GeometricLie
universe u v w t
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 12000

open LocalDuality TransferFactor

section Lift

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (a : AlgebraicFundamentalGroup.Choice F G)

local notation "BC" => GroupScheme.baseChange (algebraBaseMap F K)

/-- Each dynamic unipotent point over an algebraically closed field lifts through
any simply connected cover of the derived group. -/
theorem unipotent_mem_cover (χ : (Gm _).toGrp ⟶ (BC).obj G)
    {x : Lie.AffinePoints ((BC).obj G) K} (hx : x ∈ (Dynamic.unipotent χ).carrier _) :
    Lie.affineBaseChangeEquiv F K G K x ∈ (coverPoints F K a).range := by
  have hd : IsDerivedSubgroup ((BC).map a.derivedInclusion) :=
    a.isCover.isDerivedSubgroup.baseChange_algebra K
  have hy := Dynamic.unipotent_le_derivedSubgroup χ _ hx
  rw [← hd.isRepresentedBy.2] at hy
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hy
  rw [Lie.affineBaseChangeEquiv_target]
  let t := Lie.affineBaseChangeEquiv F K a.derived K y
  have hπ := a.isCover.isSimplyConnectedCover.isCentralIsogeny
  have := hπ.surjective
  have := hπ.locallyOfFinitePresentation
  obtain ⟨p, hp⟩ := AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_surjective
    (Ω := K) a.covering.hom.hom.left t.left
  have ht : ∃ q : Lie.AffinePoints a.cover K, q ≫ a.covering.hom.hom = t := by
    refine ⟨Over.homMk p ?_, Over.OverMorphism.ext hp⟩
    rw [← Over.w a.covering.hom.hom, ← Category.assoc, hp, Over.w t]
  obtain ⟨q, hq⟩ := ht
  refine ⟨q, ?_⟩
  change q ≫ (a.covering ≫ a.derivedInclusion).hom.hom = t ≫ a.derivedInclusion.hom.hom
  rw [Grp.comp_hom_hom, ← Category.assoc, hq]

end Lift

namespace LocalLieFamily
open PinnedTransition
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {D : BasedDatum}
    {Γ : Type v} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
    {ρ : Γ →* D.datum.Aut} {S : Set D.I} {C : LocalLevi π ρ S}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {b : RegularParameter π ρ S} {Z : ToralPoint D (SeparableClosure F)}
local notation "K" => SeparableClosure F
local notation "P" => C.P.toSplitPinning
local notation "B" => Lie.affineBaseChangeEquiv F (SeparableClosure F) C.M (SeparableClosure F)

open private PinnedTransition.normalized_galois from Langlands.Endoscopy.Weighted.PinnedGalois


variable (a : AlgebraicFundamentalGroup.Choice F C.M)

/-- Simultaneous Weyl corrections for a diagonalizer lifted to the cover. -/
structure CoverCorrection (b : RegularParameter π ρ S) (Z : ToralPoint D K) where
  g : Points K a.cover
  z : RegularCartan P
  diagonalizes : C.Diagonalizes (U.y b) Z (coverPoints F K a g)
  coords : z.x = C.L.coordinates Z
  w : Gal(K/F) → (P).rootDatum.weylGroup
  values : ∀ σ i, σ (z.value i : K) = (z.value (C.correctedPermutation σ (w σ) i) : K)
  correction : ∀ σ l, IsReducedSimpleWord P (w σ) l →
    coverPoints F K a g * (σ • coverPoints F K a g)⁻¹ = B (U.r.correction z (w σ) l)

variable [CharZero F]

theorem coverCorrection (hz : toralOrbit S Z = b.val) : Nonempty (U.CoverCorrection a b Z) := by
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  obtain ⟨z, he, -, A, hA, hL, hx, ha, -⟩ := U.represents b Z hz
  obtain ⟨m, hm⟩ := exists_cellLift U.r (z := z) hx
  let d := B m
  have hd : d ∈ (coverPoints F K a).range := by
    obtain ⟨u, hu, v, hv, heq⟩ := hm.normalized.2
    unfold d
    rw [heq, map_mul]
    exact Subgroup.mul_mem _ (unipotent_mem_cover a (P).positiveGm hu)
      (unipotent_mem_cover a (Dynamic.oppositeCocharacter (P).positiveGm) hv)
  obtain ⟨g, hg'⟩ := Subgroup.inv_mem _ hd
  have hg : d⁻¹ • (extend K C.M (U.y b)).val = A.lie.symm z.vector := by
    apply inv_smul_eq_iff.mpr
    apply A.lie.injective
    rw [A.act, hA, show (B).symm d = m from MulEquiv.symm_apply_apply _ _,
      Equiv.apply_symm_apply, hm.normalized.1]
  have hs (σ : Gal(K/F)) : IsNormalizedKostantLift P (A.lie (σ • A.lie.symm z.vector))
      (A.lie (extend K C.M (U.y b)).val) ((B).symm (σ • d)) := by
    have h := PinnedTransition.normalized_galois σ A (X := extend K C.M (U.y b)) hm.normalized
    rw [hA, MulEquiv.symm_symm] at h
    exact h
  have hw' (σ : Gal(K/F)) : ∃ w : (P).rootDatum.weylGroup,
      (∀ i, σ (z.value i : K) = (z.value (C.correctedPermutation σ w i) : K)) ∧
      ∀ l, IsReducedSimpleWord P w l → d⁻¹ * (σ • d⁻¹)⁻¹ = B (U.r.correction z w l) := by
    obtain ⟨z', hv, hz'⟩ := ha σ
    obtain ⟨y, hv', hy⟩ := A.stable σ
    rw [← RegularCartan.x_eq_of_vector_eq (hv.symm.trans hv')] at hy
    have : Finite (P).rootDatum.weylGroup := finite_weylGroup (P).rootDatum
    obtain ⟨w, hw⟩ := exists_weyl_of_invariants (P).rootDatum hy
    refine ⟨w, fun i => ?_, fun l hl => ?_⟩
    · rw [LocalLevi.correctedPermutation, Equiv.trans_apply, ← translated_value w hw]
      change σ (z.x (toralLinear K ((P).rootDatum.root i))) =
        z'.x (toralLinear K ((P).rootDatum.root ((C.P.galoisAction σ).indexEquiv i)))
      have hi : (P).rootDatum.root ((C.P.galoisAction σ).indexEquiv i) =
          (C.P.galoisAction σ).weightEquiv ((P).rootDatum.root i) :=
        ((C.P.galoisAction σ).root_weightMap_apply _ _ i).symm
      rw [he, hz', hi, ← C.L.root, C.levi.action, C.L.coordinates_apply, C.L.coordinates_apply]
      change _ = σ (Z ((ρ (π.proj σ)).weightEquiv.symm ((ρ (π.proj σ)).weightEquiv _)))
      rw [LinearEquiv.symm_apply_apply]
    · have h := hs σ
      rw [hv] at h
      rw [← correction_of_cellLift U.r C.weylM U.units hm w hw h l hl,
        map_mul, map_inv, MulEquiv.apply_symm_apply, smul_inv', inv_inv]
  choose w hw hcorr using hw'
  refine ⟨g, z, ?_, he, w, hw, ?_⟩
  · rw [hg']
    refine ⟨z.ξ, he ▸ z.tangent, ?_⟩
    rw [hL] at hg
    exact hg.trans (Lie.kernelBaseChangeLinearEquiv_target F K K C.P.inclusion (Additive.ofMul z.ξ))
  · rw [hg']
    exact hcorr

end LocalLieFamily
end Langlands.Endoscopy.Weighted
