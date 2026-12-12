import Langlands.Global.GeneralLinearResidualBlockSwapGeneralPoint
import Langlands.Global.GeneralLinearStandardFamilyBlockHeights
import Langlands.Global.AdelicEisensteinRegularityPresentationComparison

/-! # The two-block spectral line in Gram coordinates

The complementary simple roots of a standard block parabolic are its cuts.
For two blocks the relative Gram contour has one coordinate. The real first
block character, centred by the total determinant, is the real direction of
the block-swap spectral line and yields regular contours far to the right.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearStandardFamily

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.GeneralLinear (BlockShape)

variable (F : Type) [Field F] [NumberField F]

private local instance (n : ℕ) : IsAffine (groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin n) (CommRingCat.of F)
private local instance (n : ℕ) : IsAffineHom (groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  isAffineHom_groupScheme (n := Fin n) (R := CommRingCat.of F)
private local instance (n : ℕ) : Smooth (groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  smoothStatement (Fin n) (CommRingCat.of F)
private local instance (n : ℕ) : LocallyOfFiniteType
    (groupScheme (Fin n) (CommRingCat.of F)).X.hom := inferInstance

/-- The complementary simple roots of the standard index of a block shape are
the adjacent roots at its cuts. -/
def relativeSimpleRootsEquivCuts {n : ℕ} (B : BlockShape n) :
    B.cuts ≃ (family F n).relativeSimpleRoots (blockIndex F n B) := by
  classical
  let ν := Langlands.Aubert.General.RationalPointFamily.GL.upperCocharacter F n
  have hmem (a : Fin (n - 1)) :
      simpleRootCharacter F a ∈ (family F n).relativeSimpleRoots (blockIndex F n B) ↔
        a ∈ B.cuts := by
    rw [StandardParabolicFamily.relativeSimpleRoots, Finset.mem_filter,
      ArthurTruncation.mem_simpleFinset]
    change (simpleRootCharacter F a ∈ simpleRelativeRoots
      (GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)) ν ∧
      simpleRootCharacter F a ∉ blockSimpleRoots F B) ↔ _
    rw [show simpleRelativeRoots _ ν = Set.range (simpleRootCharacter F) from simpleRelativeRoots_eq F n,
      simpleRootCharacter_mem_blockSimpleRoots,
      BlockShape.mem_uncuts_iff, not_not]
    exact ⟨And.right, fun ha => ⟨⟨a, rfl⟩, ha⟩⟩
  let e (a : B.cuts) : (family F n).relativeSimpleRoots (blockIndex F n B) :=
    ⟨simpleRootCharacter F a.val, (hmem a.val).mpr a.property⟩
  refine Equiv.ofBijective e ⟨fun a b hab => ?_, fun α => ?_⟩
  · exact Subtype.ext (simpleRootCharacter_injective F (congrArg Subtype.val hab))
  · have hα := (Finset.mem_filter.mp α.property).1
    rw [ArthurTruncation.mem_simpleFinset] at hα
    change α.val ∈ simpleRelativeRoots
      (GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)) ν at hα
    rw [show simpleRelativeRoots _ ν = Set.range (simpleRootCharacter F) from simpleRelativeRoots_eq F n] at hα
    obtain ⟨a, ha⟩ := hα
    exact ⟨⟨a, (hmem a).mp (by rw [ha]; exact α.property)⟩, Subtype.ext ha⟩

/-- For a two-block shape there is one complementary simple root. -/
def relativeSimpleRootsEquivFinOne {n : ℕ} (B : BlockShape n) (hB : B.length = 2) :
    Fin 1 ≃ (family F n).relativeSimpleRoots (blockIndex F n B) :=
  ((Fintype.equivFinOfCardEq (α := B.cuts) (by rw [Fintype.card_coe, B.cuts_card, hB])).symm).trans
    (relativeSimpleRootsEquivCuts F B)

end Langlands.Global.GeneralLinearStandardFamily

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open GeneralLinearStandardFamily
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry AdelicBlockDeterminantCharacter

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "Q" => blockParabolicScheme (Fin N) 𝕜 (blockShapeWeight B)
local notation "q" => blockParabolicHom (Fin N) 𝕜 (blockShapeWeight B)
local notation "m" => blockLeviInclusion F B
local notation "D" => blockRootData F B
local notation "fam" => family F N
local notation "I" => GeneralLinearStandardFamily.blockIndex F N B
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "v" => relativeBlockParameter F B (firstBlock r t)

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
private local instance : Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  ((fam).rootPresentation I).mono_groupHom_f

/-- Real source coordinates for the two-block Gram contour. -/
def blockSwapLineCoordinates : (Fin 1 → ℝ) →ₗ[ℝ] RealCharacterParameter F P :=
  (LinearMap.proj (0 : Fin 1)).smulRight v

theorem blockSwapLineCoordinates_mem_relative (x : Fin 1 → ℝ) :
    blockSwapLineCoordinates F r t x ∈ relativeParameterSpace (F := F) ((fam).p I) :=
  Submodule.smul_mem _ _ (relativeBlockParameter_mem F B (firstBlock r t))

set_option maxHeartbeats 700000 in
omit [NumberField F] in
/-- The complexification of the centred first block character is the line
direction transported to the standard parabolic family. -/
theorem realToComplexParameter_relativeBlockParameter_firstBlock :
    realToComplexParameter P v = blockSwapLineFamilyParameter F r t := by
  let χ (j : Fin (B).length) := blockCharacter F B j
  let a : ℂ := ((r + 1 : ℕ) : ℂ) / (N : ℕ)
  let b : ℂ := ((t + 1 : ℕ) : ℂ) / (N : ℕ)
  let u₁ : ComplexCharacterParameter F P := (1 : ℂ) ⊗ₜ[ℤ] χ (firstBlock r t)
  let u₂ : ComplexCharacterParameter F P := (1 : ℂ) ⊗ₜ[ℤ] χ (secondBlock r t)
  have hsum : ∑ j : Fin (B).length, (1 : ℂ) ⊗ₜ[ℤ] χ j = u₁ + u₂ :=
    Fin.sum_univ_two _
  have hsize : (B).size (firstBlock r t) = r + 1 := rfl
  have hcoef : 1 - a = b := by
    dsimp only [a, b]
    have hN : ((N : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
    push_cast at hN ⊢
    field_simp
    ring
  rw [relativeBlockParameter, map_sub, map_smul, map_sum]
  simp only [realToComplexParameter_tmul, Complex.ofReal_one, hsize]
  change u₁ - (((((r + 1 : ℕ) : ℝ) / (N : ℕ) : ℝ) : ℂ)) •
        (∑ j : Fin (B).length, (1 : ℂ) ⊗ₜ[ℤ] χ j) = _
  rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_natCast, hsum]
  change u₁ - a • (u₁ + u₂) = _
  calc
    u₁ - a • (u₁ + u₂) = (1 - a) • u₁ + (-a) • u₂ := by module
    _ = blockSwapLineFamilyParameter F r t := by
      rw [hcoef, blockSwapLineFamilyParameter, lineParameter, map_add]
      change b • u₁ + (-a) • u₂ =
        b ⊗ₜ[ℤ] χ (firstBlock r t) + (-a) ⊗ₜ[ℤ] χ (secondBlock r t)
      simp only [u₁, u₂, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

omit [NumberField F] in
/-- The vertical parameter in the compact-height Gram identity is `s λ₁`
with `s = σ(0) + 2π i x(0)` in the two-block coordinates. -/
theorem blockSwapLineCoordinates_vertical (σ x : Fin 1 → ℝ) :
    realToComplexParameter P (blockSwapLineCoordinates F r t σ) +
        imaginaryParameter F P (((2 * Real.pi) • blockSwapLineCoordinates F r t) x) =
      ((σ 0 : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) •
        blockSwapLineFamilyParameter F r t := by
  change realToComplexParameter P (σ 0 • v) +
      imaginaryParameter F P ((2 * Real.pi) • (x 0 • v)) = _
  rw [imaginaryParameter_eq_I_smul, ← mul_smul, map_smul, map_smul,
    realToComplexParameter_relativeBlockParameter_firstBlock F r t, add_smul]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, mul_comm Complex.I]
  rfl

set_option maxHeartbeats 1600000 in
/-- Far enough to the right, the entire translated line satisfies the
regularity threshold of the standard family at the source block index. -/
theorem exists_isRegularParameter_blockSwapLineFamilyParameter
    [Fintype (relativeWeylGroup (fam).i)] (R : ℝ) :
    ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
      ((fam).rootPresentation I).IsRegularParameter
        ((fam).isCompatible I).splitComponent.isCentralSplitTorus.1.1
        (fam).maximalSplit.isSplitSubtorus.1 R (z • blockSwapLineFamilyParameter F r t) := by
  classical
  have hG := isConnectedReductive_generalLinear F (Fin N)
  let : Mono (D).root.data.i.hom.hom.left := (D).torus_mono
  let : Fintype (relativeWeylGroup (D).root.data.i) := @Fintype.ofFinite _ (D).finite_weylGroup
  let : Mono (CommGroupScheme.groupHom (D).root.data.f).hom.hom.left := (D).factor_mono
  let e := parabolicIso F B
  have he : e.inv ≫ (fam).p I = q := by
    rw [← parabolicIso_hom_comp F B]
    exact Iso.inv_hom_id_assoc e _
  have hP : SubgroupFunctor.range ((fam).p I) = SubgroupFunctor.range q := by
    rw [range_p_blockIndex, (isRepresentedBy_blockParabolic (Fin N) 𝕜 _).2,
      blockParabolic_blockShapeWeight]
  have hM : SubgroupFunctor.range ((fam).l I ≫ (fam).p I) = SubgroupFunctor.range (m ≫ q) := by
    rw [range_l_comp_p_blockIndex, blockLeviInclusion_comp,
      (isRepresentedBy_blockLevi (Fin N) 𝕜 _).2, blockLevi_blockShapeWeight]
  obtain ⟨R', hreg⟩ := rootPresentationRegularityComparison F G P ((fam).M I) Q _
    ((fam).A I) (D).A ((fam).p I) ((fam).l I) ((fam).a I) ((fam).rootPresentation I)
    q m (D).a (D).root ((fam).isCompatible I).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 (D).splitComponent (D).splitTorus
    hG e.inv he hP hM R
  obtain ⟨σ, hσ⟩ := exists_isRegularParameter_lineParameter F r t R'
  refine ⟨σ, fun z hz => hreg _ ?_⟩
  have hres : parameterRestrict e.inv (z • blockSwapLineFamilyParameter F r t) =
      z • lineParameter F r t := by
    rw [map_smul]
    change z • (parameterRestrictIsoEquiv e).symm
      (parameterRestrictIsoEquiv e (lineParameter F r t)) = _
    rw [LinearEquiv.symm_apply_apply]
  rw [hres]
  exact hσ z hz

end Langlands.Global.GeneralLinearResidual
