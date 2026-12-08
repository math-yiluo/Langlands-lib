import Langlands.Global.GeneralLinearAdjacentSwapSectionEulerProduct
import Langlands.Global.GeneralLinearResidualBlockSwapConvergence

/-! # The adjacent-swap Euler product in a half-plane of absolute convergence -/

noncomputable section

universe u uQ

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open GeneralLinear (BlockShape)
open AdelicBlockParabolic AdelicBlockScalarSections
open GeneralLinearBlockSection CuspidalPairEisenstein GeneralLinearResidual
open PrimitiveAdelicHeight (standardCompact)
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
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

private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (Adeles F)) :=
  borel _

variable {k n : ℕ} {m : Fin k → ℕ} (hm : ∑ i, (m i + 1) = n + 1)
variable (j : ℕ) (h : j + 1 < k)

local notation "B" => CuspidalBlockInduction.blockShape hm
local notation "i₀" => (Fin.mk j (Nat.lt_of_succ_lt h) : Fin k)
local notation "i₁" => (Fin.mk (j + 1) h : Fin k)
local notation "G" => groupScheme (Fin (n + 1)) (CommRingCat.of F)
local notation "P" => blockParabolicScheme (Fin (n + 1)) (CommRingCat.of F) (blockShapeWeight B)
local notation "p" => blockParabolicHom (Fin (n + 1)) (CommRingCat.of F) (blockShapeWeight B)

/-- The adjacent-swap kernel integrated over the matrices integral outside `S`. -/
def adjacentSwapBlockSectionRestrictedIntegral (φ : AdelicGL F (n + 1) → ℂ)
    (l : AdelicGL F (n + 1)) (S : Finset (FinitePlace F)) (z : ℂ) : ℂ :=
  ∫ Y in integralOutside F (m i₀) (m i₁) S,
    adjacentSwapBlockSectionKernel hm j h φ l z Y
      ∂rectangleMeasure F (m i₁ + 1) (m i₀ + 1)

variable [CompactSpace (AdeleQuotient F)]
variable {T : ∀ i, CuspidalOperatorRealization F (m i)} {φ : AdelicGL F (n + 1) → ℂ}

/-- At a standard compact point the adjacent-swap kernel of a block section has a
right half-plane of absolute convergence. -/
theorem exists_integrable_adjacentSwapBlockSectionKernel (l : standardCompact F (n + 1))
    (hφ : IsBlockSection hm T φ) :
    ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
      Integrable (adjacentSwapBlockSectionKernel hm j h φ l.val z)
        (rectangleMeasure F (m i₁ + 1) (m i₀ + 1)) := by
  obtain ⟨σ, hσ⟩ :=
    exists_integrable_blockSwapTwistedKernel (adjacentSwapTwistedRestriction_isSection hm j h l hφ)
  exact ⟨σ, fun z hz => hσ z hz 1⟩

set_option maxHeartbeats 800000 in
/-- For a block section spherical outside `S`, the adjacent-swap kernel is integrable
in a right half-plane and the intertwining integral factors there as the partial pair
scalar times the restricted integral. -/
theorem intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul_in_halfPlane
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
        (rectangleMeasure F (m i₁ + 1) (m i₀ + 1)) ∧
      (isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV
          (permPoint (CommRingCat.of F) ((B).blockPermutation ((B).adjacentSwap j h)))
          (φ ∘ adelicEquiv F (n + 1)) (determinantParameter F B s)
          ((adelicEquiv F (n + 1)).symm l.val) =
        partialBlockSwapScalar D D' hD hD' (s i₀ - s i₁) *
          adjacentSwapBlockSectionRestrictedIntegral hm j h φ l.val S (s i₀ - s i₁) := by
  obtain ⟨σint, hσint⟩ := exists_integrable_adjacentSwapBlockSectionKernel hm j h l hφ
  obtain ⟨σeuler, hσeuler⟩ :=
    intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul_of_isBlockSection
      hm j h iU jV hU hV hUu l hD hD' Dd hDd hφ hsph
  refine ⟨max σint σeuler, fun s hs => ?_⟩
  have hint := hσint (s i₀ - s i₁) ((le_max_left _ _).trans_lt hs)
  exact ⟨hint, hσeuler s ((le_max_right _ _).trans_lt hs) hint⟩

end Langlands.Global.GeneralLinearIntertwiningLevi
