import Langlands.Global.GeneralLinearAdjacentSwapSectionSlice
import Langlands.Global.Factors.CuspidalPairEisensteinOpenCellPointwise
import Langlands.Automorphic.FiniteLevelSlices

/-! # The partial Euler product of an adjacent-swap intertwining integral -/

noncomputable section

universe u uQ

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions
open scoped Classical BigOperators CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open GeneralLinear (BlockShape)
open AdelicBlockScalarSections AdelicBlockDeterminantCharacter PrimitiveAdelicHeight
open GeneralLinearBlockSection CuspidalPairEisenstein GeneralLinearResidual
open CuspidalPairEisenstein.OpenCellPointwise CuspidalPairEisenstein.OpenCellExhaustion
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation
  continuous_evaluateSmoothSlices evaluateSmoothSlices)
open Automorphic.RealPlaceNormPowerTwist (normPower_adelicDeterminant)
open RankinSelbergGlobal (rectangleMeasure)

variable {F : Type u} [Field F] [NumberField F]

private local instance (d : ℕ) : IsAffine (groupScheme (Fin d) (CommRingCat.of F)).X.left :=
  isAffine_groupScheme (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) : Smooth (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  smoothStatement (Fin d) (CommRingCat.of F)

private local instance (d : ℕ) :
    LocallyOfFiniteType (groupScheme (Fin d) (CommRingCat.of F)).X.hom :=
  inferInstance

private local instance (d : ℕ) (E : BlockShape d) :
    IsAffine (blockParabolicScheme (Fin d) (CommRingCat.of F) (blockShapeWeight E)).X.left :=
  blockParabolic_isAffine F E

private local instance (d : ℕ) (E : BlockShape d) :
    IsClosedImmersion (blockParabolicHom (Fin d) (CommRingCat.of F)
      (blockShapeWeight E)).hom.hom.left :=
  isClosedSubgroup_blockParabolicHom (Fin d) (CommRingCat.of F) (blockShapeWeight E)

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsClosedImmersion (blockUnipotentHom (Fin d) (CommRingCat.of F) w).hom.hom.left :=
  isClosedSubgroup_blockUnipotentHom (Fin d) (CommRingCat.of F) w

private local instance (d : ℕ) (w : Fin d → ℤ) :
    IsAffine (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.left :=
  letI : IsAffineHom (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.hom :=
    (isClosedSubgroup_blockUnipotentHom (Fin d) (CommRingCat.of F) w).isAffineHom
  isAffine_of_isAffineHom (blockUnipotentScheme (Fin d) (CommRingCat.of F) w).X.hom

private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (Adeles F)) :=
  borel _

private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (Adeles F)) := ⟨rfl⟩

private theorem determinantNorm_openCell {r t : ℕ}
    (Y : Matrix (Fin (t + 1)) (Fin (r + 1)) (Adeles F)) :
    determinantNorm F (r + t + 2) (openCellWeyl F r t * openCellUnipotent F r t Y) = 1 := by
  apply Units.ext
  apply NNReal.coe_injective
  change absDet F (r + t + 2) (openCellWeyl F r t * openCellUnipotent F r t Y) = 1
  rw [absDet_mul, absDet_openCellWeyl, absDet_openCellUnipotent, one_mul]

private theorem blockSwapStandardIntegral_at_one {r t : ℕ}
    (f : AdelicGL F (r + t + 2) → ℂ) (s : ℂ) :
    blockSwapStandardIntegral F r t (blockSwapSchemeSection F r t f)
        (s • lineParameter F r t) 1 =
      ∫ Y, blockSwapTwistedKernel f s 1 Y ∂rectangleMeasure F (t + 1) (r + 1) := by
  rw [blockSwapStandardIntegral,
    intertwiningIntegral_blockSwap_matrix _ _ _ _ _
      (range_blockUnipotentInclusion_comp (F := F) (r := r) (t := t))
      (isRepresentedBy_blockUnipotent _ _ _).2]
  simp only [blockSwapMatrixIntegrand_eq_blockSwapTwistedKernel, map_one]

variable {k n : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = n + 1)
variable (j : ℕ) (h : j + 1 < k)

local notation "B" => CuspidalBlockInduction.blockShape hm
local notation "i₀" => (Fin.mk j (Nat.lt_of_succ_lt h) : Fin k)
local notation "i₁" => (Fin.mk (j + 1) h : Fin k)
local notation "ι" => adjacentSwapMatrixEmbedding B j h (r := m i₀) (t := m i₁) rfl rfl
local notation "ψ" => adjacentSwapTwistedRestriction B j h (r := m i₀) (t := m i₁) rfl rfl
  (adjacentSwapRestrictionExponent B j)
local notation "G" => groupScheme (Fin (n + 1)) (CommRingCat.of F)
local notation "P" => blockParabolicScheme (Fin (n + 1)) (CommRingCat.of F) (blockShapeWeight B)
local notation "p" => blockParabolicHom (Fin (n + 1)) (CommRingCat.of F) (blockShapeWeight B)

/-- The two-block open-cell kernel of the normalized adjacent-swap
restriction, at the identity of the two-block group. -/
def adjacentSwapBlockSectionKernel (φ : AdelicGL F (n + 1) → ℂ) (l : AdelicGL F (n + 1))
    (s : ℂ) : Matrix (Fin (m i₁ + 1)) (Fin (m i₀ + 1)) (Adeles F) → ℂ :=
  blockSwapTwistedKernel (ψ φ l) s 1

/-- The determinant twist in the normalized restriction is trivial at
every point of the open integration cell. -/
theorem adjacentSwapBlockSectionKernel_eq (φ : AdelicGL F (n + 1) → ℂ) (l : AdelicGL F (n + 1))
    (s : ℂ) :
    adjacentSwapBlockSectionKernel hm j h φ l s =
      blockSwapTwistedKernel (fun x => φ (ι x * l)) s 1 := by
  funext Y
  simp only [adjacentSwapBlockSectionKernel, blockSwapTwistedKernel, Oneplace.twisted, mul_one,
    adjacentSwapTwistedRestriction_apply]
  rw [normPower_adelicDeterminant, determinantNorm_openCell]
  simp

variable [CompactSpace (AdeleQuotient F)]
variable {T : ∀ i, CuspidalOperatorRealization F (m i)} {φ : AdelicGL F (n + 1) → ℂ}

private theorem blockSection_continuous (hφ : IsBlockSection hm T φ) : Continuous φ := by
  obtain ⟨J, hJ⟩ := hφ.2.1
  let fs (b : FiniteAdelicGL F (n + 1)) : ArchimedeanGL.SmoothFunctions F (n + 1) :=
    ⟨_, hφ.1 b⟩
  have hfs (b : FiniteAdelicGL F (n + 1)) (c : J) : fs (b * c.val) = fs b := by
    apply Subtype.ext
    funext a
    change φ (AdelicGL.pair F (n + 1) a (b * c.val)) = φ (AdelicGL.pair F (n + 1) a b)
    rw [← hJ c (AdelicGL.pair F (n + 1) a b), AdelicGL.pair_mul_right,
      AdelicGL.infinite_ofFinite, AdelicGL.finite_ofFinite, mul_one]
  have he : evaluateSmoothSlices F (n + 1) fs = φ := by
    funext x
    exact congrArg φ (AdelicGL.pair_projections F (n + 1) x)
  rw [← he]
  exact continuous_evaluateSmoothSlices F (n + 1) fs J hfs

private theorem blockSection_isLeftInvariantUnder
    {U : GroupScheme (Spec (CommRingCat.of F))} (iU : U ⟶ P)
    (hU : SubgroupFunctor.range (iU ≫ p) =
      blockUnipotent (Fin (n + 1)) (CommRingCat.of F) (blockShapeWeight B))
    (hφ : IsBlockSection hm T φ) :
    IsLeftInvariantUnder F G (parabolicUnipotentImage F p iU)
      (φ ∘ adelicEquiv F (n + 1)) := by
  intro x hx g
  have hx' : x ∈ AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (iU ≫ p)) := hx
  rw [hU, blockUnipotent_blockShapeWeight] at hx'
  have hxmat : adelicEquiv F (n + 1) x ∈ (B).unipotentSubgroup (Adeles F) :=
    (mem_ofMatrixSubgroups_affinePoints_iff (CommRingCat.of F)
      (CommAlgCat.of F (Adeles F)) x
      (hH := fun f _ hg => by
        rw [← blockUnipotentSubgroup_blockShapeWeight] at hg ⊢
        exact map_mem_blockUnipotentSubgroup _ f.hom hg)).mp hx'
  simp only [Function.comp_apply, map_mul]
  exact hφ.2.2.2.1 ⟨_, hxmat⟩ _

set_option maxHeartbeats 1600000 in
/-- For a block section spherical outside `S`, the adjacent-swap integral
at a standard compact point factors, in a right half-plane with integrable
kernel, as the partial pair scalar times the integral over the matrices
integral outside `S`. -/
theorem intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul_of_isBlockSection
    {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ P) (jV : V ⟶ G)
    [IsAffine V.X.left] [IsClosedImmersion jV.hom.hom.left]
    (hU : SubgroupFunctor.range (iU ≫ p) =
      blockUnipotent (Fin (n + 1)) (CommRingCat.of F) (blockShapeWeight B))
    (hV : SubgroupFunctor.range jV =
      blockUnipotent (Fin (n + 1)) (CommRingCat.of F)
        (blockShapeWeight ((B).permute ((B).adjacentSwap j h))))
    (hUu : IsUnipotent U)
    (l : standardCompact F (n + 1))
    {D : CuspidalSpectralPresentation.{u, uQ} (T i₀)}
    {D' : CuspidalSpectralPresentation.{u, uQ} (dualRealization (T i₁))}
    {S : Finset (FinitePlace F)} (hD : D.exceptional ⊆ S) (hD' : D'.exceptional ⊆ S)
    (Dd : CuspidalSpectralPresentation.{u, uQ} (T i₁)) (hDd : Dd.exceptional ⊆ S)
    (hφ : IsBlockSection hm T φ) (hsph : IsBlockSphericalSectionOutside hm T S φ) :
    ∃ σ : ℝ, ∀ s : Fin k → ℂ, σ < (s i₀ - s i₁).re →
      Integrable (adjacentSwapBlockSectionKernel hm j h φ l.val (s i₀ - s i₁))
        (rectangleMeasure F (m i₁ + 1) (m i₀ + 1)) →
      (isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV
          (permPoint (CommRingCat.of F) ((B).blockPermutation ((B).adjacentSwap j h)))
          (φ ∘ adelicEquiv F (n + 1)) (determinantParameter F B s)
          ((adelicEquiv F (n + 1)).symm l.val) =
        partialBlockSwapScalar D D' hD hD' (s i₀ - s i₁) *
          ∫ Y in integralOutside F (m i₀) (m i₁) S,
            adjacentSwapBlockSectionKernel hm j h φ l.val (s i₀ - s i₁) Y
              ∂rectangleMeasure F (m i₁ + 1) (m i₀ + 1) := by
  obtain ⟨Dd', hDd'⟩ : ∃ E : CuspidalSpectralPresentation.{u, uQ}
      (dualRealization (dualRealization (T i₁))), E.exceptional ⊆ S := by
    rw [dualRealization_dualRealization]
    exact ⟨Dd, hDd⟩
  obtain ⟨σ, hσ⟩ := blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul hD hD' Dd' hDd'
    (adjacentSwapTwistedRestriction_isSection hm j h l hφ)
    (adjacentSwapTwistedRestriction_isSphericalSectionOutside hm j h l hsph)
  refine ⟨σ, fun s hs hint => ?_⟩
  have hkernel := hσ (s i₀ - s i₁) hs 1
    (fun _ _ => by rw [map_one, map_one]; exact one_mem _)
    (by rw [map_one]; exact hint)
  rw [map_one] at hkernel
  have hK : (adelicEquiv F (n + 1)).symm l.val ∈ standardCompactPoints F (n + 1) := by
    change adelicEquiv F (n + 1) ((adelicEquiv F (n + 1)).symm l.val) ∈ standardCompact F (n + 1)
    rw [MulEquiv.apply_symm_apply]
    exact l.property
  have hcont : Continuous (φ ∘ adelicEquiv F (n + 1)) :=
    (blockSection_continuous hm hφ).comp (adelicHomeomorph F (n + 1)).continuous
  rw [intertwiningIntegral_adjacentSwap_eq_blockSwapStandardIntegral B j h iU jV hU hV hUu
    (blockSection_isLeftInvariantUnder hm iU hU hφ) hcont s
    (r := m i₀) (t := m i₁) rfl rfl hK,
    ← blockSwapSchemeSection_adjacentSwapRestriction B j h (r := m i₀) (t := m i₁) rfl rfl]
  have he :
      adjacentSwapRestriction F B j h (r := m i₀) (t := m i₁) rfl rfl
        (φ ∘ adelicEquiv F (n + 1)) ((adelicEquiv F (n + 1)).symm l.val) =
      fun x => φ (ι x * l.val) :=
    funext (adjacentSwapRestriction_eq_matrix B j h rfl rfl φ l.val)
  rw [blockSwapStandardIntegral_at_one] at hkernel
  change (∫ Y, adjacentSwapBlockSectionKernel hm j h φ l.val (s i₀ - s i₁) Y
      ∂rectangleMeasure F (m i₁ + 1) (m i₀ + 1)) = _ at hkernel
  rw [he, blockSwapStandardIntegral_at_one, ← adjacentSwapBlockSectionKernel_eq hm j h]
  exact hkernel

end Langlands.Global.GeneralLinearIntertwiningLevi
