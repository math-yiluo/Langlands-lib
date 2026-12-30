import Langlands.Endoscopy.Weighted.FacetChevalleyLieCoordinates
import Langlands.Endoscopy.Weighted.FacetPairedOrigin
import Langlands.Geometry.Building.TameDescent.RamificationTower
import Langlands.GroupScheme.Lie.RingBracketBaseChange

/-! # Pinned Lie matrices along a splitting field embedding -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open LocalGalois.Separable IsLocalRing SplitExistence
open Langlands.Geometry.Building Langlands.LocalField
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj GeometricLie RationalLie ValuativeRel
open scoped Langlands.GroupScheme.Lie.FieldLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

section Extension

variable {F l K : Type u} [Field F] [Field l] [Algebra F l] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {p : SplitPinning (baseChanged F l G)}
  {E : ChevalleyData p.rootDatum p.base} (M : E.ChevGroup l)

local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth

variable [Algebra l K] [IsScalarTower F l K]

/-- Pinned Lie matrices in a test field over the splitting field. -/
def pinnedMatrixExtension (K : Type u) [Field K] [Algebra F K] [Algebra l K]
    [IsScalarTower F l K] :
    Additive (lieKernel G K) →ₗ[K] Matrix (Fin E.n) (Fin E.n) K :=
  ((M.lieMat K).comp (Lie.targetMapLinear (p.chevalleyIso M).groupIso.inv K)).comp
    (Lie.kernelBaseChangeLinearEquiv F l G K).symm.toLinearMap

attribute [local instance 100] LieRing.ofAssociativeRing

theorem pinnedMatrixExtension_lie [LocallyOfFiniteType G.X.hom] (v w : Additive (lieKernel G K)) :
    pinnedMatrixExtension M K ⁅v, w⁆ =
      pinnedMatrixExtension M K v * pinnedMatrixExtension M K w -
        pinnedMatrixExtension M K w * pinnedMatrixExtension M K v := by
  let e := Lie.kernelBaseChangeLinearEquiv F l G K
  have he : e.symm ⁅v, w⁆ = ⁅e.symm v, e.symm w⁆ := by
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, Lie.kernelBaseChangeLinearEquiv_lie_ring,
      LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  let m := (GeneralLinear.DualNumber.pointKernelLieEquiv
    (n := Fin E.n) (R := CommRingCat.of l) (A := K)).symm.toLieHom.comp
      ((Lie.targetMapLieHom M.i K).comp (Lie.targetMapLieHom (p.chevalleyIso M).groupIso.inv K))
  change m (e.symm ⁅v, w⁆) = m (e.symm v) * m (e.symm w) - m (e.symm w) * m (e.symm v)
  rw [he, LieHom.map_lie, Ring.lie_def]

theorem pinnedMatrixExtension_map (v : Additive (lieKernel (baseChanged F l G) l)) :
    pinnedMatrixExtension M K (lieAlongEmbedding G (IsScalarTower.toAlgHom F l K) v) =
      (pinnedLieMatrix M v).map (algebraMap l K) := by
  let f := Algebra.ofId l K
  have h : lieAlongEmbedding G (IsScalarTower.toAlgHom F l K) v =
      Lie.kernelBaseChangeLinearEquiv F l G K (lieKernelMapLinear (baseChanged F l G) f v) :=
    (Lie.kernelBaseChangeLinearEquiv_naturality F l G f v).symm
  rw [h]
  simp only [pinnedMatrixExtension, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, lieKernelTargetLinear_map, M.lieMat_map]
  rfl

end Extension

open private CommonMatrix.recover from Langlands.Endoscopy.Weighted.FacetRootMatrixPropagationProof

variable {k : Type r} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}

local notation "K" => SeparableClosure F
local notation "O" => sepClosureIntegers F
local notation "Ω" => AlgebraicClosure k

/-- A scalar relating two integral matrix pairs with nonzero residue on the
same line has valuation zero. -/
theorem CommonMatrix.ord_eq_zero_of_smul {n : ℕ} {x : Matrix (Fin n) (Fin n) K}
    {z : Matrix (Fin n) (Fin n) Ω} {c : K} {d : Ω} (h : CommonMatrix B x z)
    (h' : CommonMatrix B (c • x) (d • z)) (hne : d • z ≠ 0) :
    algebraicExtensionAddValuation F K c = 0 := by
  obtain ⟨t, ht, ht'⟩ := CommonMatrix.recover h h' hne
  rw [← ht]
  refine le_antisymm (not_lt.mp ?_) ((mem_sepClosureIntegers_iff_addValuation _).mp t.2)
  intro hpos
  have hz := (residue_eq_zero_iff_addValuation t).mpr hpos
  change B.extensionIntegersResidue (residue O t) = d at ht'
  rw [hz, map_zero] at ht'
  exact hne (by rw [← ht', zero_smul])

theorem localFieldOrder_eq_zero_of_embedding
    {l : Type u} [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l]
    (j : l →ₐ[F] K) (hv : IsValuationExtension F l) (c : lˣ)
    (hc : algebraicExtensionAddValuation F K (j c) = 0) :
    localFieldOrder l c = 0 := by
  let : ValuativeExtension F l := ⟨hv⟩
  have he := isRamificationIndex_integerRing F l
  have h (b : lˣ) (hb : algebraicExtensionAddValuation F K (j b) = 0) :
      0 ≤ localFieldOrder l b := by
    have hle := (le_embedding_valuation_iff j hv he 0 (b : l)).mp (by rw [hb, WithTop.coe_zero])
    have horder : algebraicExtensionAddValuation l l b = (localFieldOrder l b : WithTop ℝ) :=
      algebraicExtensionAddValuation_base_unit l l b
    rwa [mul_zero, horder, WithTop.coe_le_coe] at hle
  have hinv := h c⁻¹ (by rw [Units.val_inv_eq_inv_val, map_inv₀, AddValuation.map_inv, hc, neg_zero])
  rw [show localFieldOrder l c⁻¹ = -localFieldOrder l c by simp [localFieldOrder]] at hinv
  exact le_antisymm (neg_nonneg.mp hinv) (h c hc)

end Langlands.Endoscopy.Weighted.Facet
