import Langlands.Global.GeneralLinearAdjacentSwapPartialNormalization
import Langlands.Global.GeneralLinearResidualBlockSwapLineContinuation

/-! # Meromorphic continuation of a spherical block section's adjacent-swap integral -/

noncomputable section

universe u uQ

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open scoped BigOperators CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.GeneralLinearIntertwiningLevi

open AdelicGroupPoints GeneralLinearGroupPoints AdelicBlockEisensteinGeometry
open GeneralLinear (BlockShape)
open AdelicBlockParabolic
open GeneralLinearBlockSection CuspidalPairEisenstein GeneralLinearResidual
open PrimitiveAdelicHeight (standardCompact)
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation)
open CuspidalPairBoundaryNonvanishing (IsPartialPairLFunction)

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

/-- A meromorphic continuation in the adjacent parameter difference, from a domain of
agreement with the compact-point integral. -/
def IsAdjacentSwapLineContinuation {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ P) (jV : V ⟶ G)
    [IsAffine V.X.left] [IsClosedImmersion jV.hom.hom.left]
    (φ : AdelicGL F (n + 1) → ℂ) (l : standardCompact F (n + 1)) (Mline : ℂ → ℂ) : Prop :=
  Meromorphic Mline ∧
    ∃ σ : ℝ, ∀ s : Fin k → ℂ, σ < (s i₀ - s i₁).re →
      Mline (s i₀ - s i₁) = adjacentSwapCompactIntegral hm j h iU jV φ l s

variable [CompactSpace (AdeleQuotient F)]
variable {T : ∀ i, CuspidalOperatorRealization F (m i)} {φ : AdelicGL F (n + 1) → ℂ}

set_option maxHeartbeats 1400000 in
/-- The adjacent-swap integral of a block section spherical outside `S` extends
meromorphically as a function of the adjacent difference at a standard compact point.
If the partial pair `L`-function is given, its partial normalization extends the
restricted integral. -/
theorem exists_adjacentSwapLineContinuation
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
    ∃ Mline : ℂ → ℂ, IsAdjacentSwapLineContinuation hm j h iU jV φ l Mline ∧
      ∀ L : ℂ → ℂ, IsPartialPairLFunction D D' hD hD' L →
        Meromorphic (partialNormalizedBlockSwapValue L Mline) ∧
        ∃ σ : ℝ, ∀ z : ℂ, σ < z.re → partialNormalizedBlockSwapValue L Mline z =
          adjacentSwapBlockSectionRestrictedIntegral hm j h φ l.val S z := by
  have hψ := adjacentSwapTwistedRestriction_isSection hm j h l hφ
  have hψs := adjacentSwapTwistedRestriction_isSphericalSectionOutside hm j h l hsph
  obtain ⟨Dd', hDd'⟩ : ∃ E : CuspidalSpectralPresentation.{u, uQ}
      (dualRealization (dualRealization (T i₁))), E.exceptional ⊆ S := by
    rw [dualRealization_dualRealization]
    exact ⟨Dd, hDd⟩
  obtain ⟨σM, hσM⟩ := exists_meromorphic_blockSwapStandardIntegral F (m i₀) (m i₁) hψ
  obtain ⟨Mline, hMm, hM⟩ := hσM 1 (one_mem _)
  obtain ⟨σI, hσI⟩ := exists_integrable_adjacentSwapBlockSectionKernel hm j h l hφ
  obtain ⟨σE, hσE⟩ := blockSwapStandardIntegral_eq_partialBlockSwapScalar_mul hD hD' Dd' hDd' hψ hψs
  let σ₀ := max σM (max σI σE)
  have hfact (z : ℂ) (hz : σ₀ < z.re) :
      Mline z = partialBlockSwapScalar D D' hD hD' z *
        adjacentSwapBlockSectionRestrictedIntegral hm j h φ l.val S z := by
    have hIE := (le_max_right σM (max σI σE)).trans_lt hz
    refine (hM z ((le_max_left σM (max σI σE)).trans_lt hz)).trans ?_
    have hE := hσE z ((le_max_right σI σE).trans_lt hIE) 1
      (fun _ _ => by rw [map_one, map_one]; exact one_mem _)
      (by rw [map_one]; exact hσI z ((le_max_left σI σE).trans_lt hIE))
    simpa only [map_one, adjacentSwapBlockSectionRestrictedIntegral, adjacentSwapBlockSectionKernel] using hE
  obtain ⟨σA, hσA⟩ :=
    intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul_in_halfPlane
      hm j h iU jV hU hV hUu l hD hD' Dd hDd hφ hsph
  refine ⟨Mline, ⟨hMm, max σ₀ σA, fun s hs => ?_⟩, fun L hL => ?_⟩
  · rw [hfact _ ((le_max_left σ₀ σA).trans_lt hs), adjacentSwapCompactIntegral,
      (hσA s ((le_max_right σ₀ σA).trans_lt hs)).2]
  · exact ⟨meromorphic_partialNormalizedBlockSwapValue (meromorphicOn_univ.mp hL.1) hMm,
      exists_partialNormalizedBlockSwapValue_eq hL hfact⟩

end Langlands.Global.GeneralLinearIntertwiningLevi
