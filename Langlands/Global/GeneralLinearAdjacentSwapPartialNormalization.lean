import Langlands.Global.GeneralLinearAdjacentSwapEulerProductConvergence
import Langlands.Global.GeneralLinearResidualBlockSwapHolomorphy
import Langlands.Global.GeneralLinearResidualBlockSwapPartialNormalization

/-! # Partial normalization of the compact-point adjacent-swap integral -/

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
open CuspidalPairBoundaryNonvanishing (IsPartialPairLFunction)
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

/-- The adjacent-swap intertwining integral at a standard compact point, in block
determinant coordinates. -/
def adjacentSwapCompactIntegral {U V : GroupScheme (Spec (CommRingCat.of F))}
    (iU : U ⟶ P) (jV : V ⟶ G)
    [IsAffine V.X.left] [IsClosedImmersion jV.hom.hom.left]
    (φ : AdelicGL F (n + 1) → ℂ) (l : standardCompact F (n + 1))
    (s : Fin k → ℂ) : ℂ :=
  (isIwasawaCompact_blockParabolic F B).intertwiningIntegral iU jV
    (permPoint (CommRingCat.of F) ((B).blockPermutation ((B).adjacentSwap j h)))
    (φ ∘ adelicEquiv F (n + 1)) (determinantParameter F B s)
    ((adelicEquiv F (n + 1)).symm l.val)

variable [CompactSpace (AdeleQuotient F)]
variable {T : ∀ i, CuspidalOperatorRealization F (m i)} {φ : AdelicGL F (n + 1) → ℂ}

/-- The restricted integral of an adjacent-swap kernel of a block section is holomorphic
in a right half-plane. -/
theorem exists_differentiableOn_adjacentSwapBlockSectionRestrictedIntegral
    (l : standardCompact F (n + 1)) (S : Finset (FinitePlace F))
    (hφ : IsBlockSection hm T φ) :
    ∃ σ : ℝ, DifferentiableOn ℂ (adjacentSwapBlockSectionRestrictedIntegral hm j h φ l.val S)
      {z | σ < z.re} := by
  obtain ⟨σ, hσ⟩ := exists_differentiableOn_integral_blockSwapTwistedKernel
    (adjacentSwapTwistedRestriction_isSection hm j h l hφ)
  exact ⟨σ, hσ 1 ((rectangleMeasure F (m i₁ + 1) (m i₀ + 1)).restrict
    (integralOutside F (m i₀) (m i₁) S)) Measure.restrict_le_self⟩

set_option maxHeartbeats 800000 in
/-- Given a meromorphic continuation of an adjacent-swap evaluation along a parameter
slice realizing the adjacent difference, dividing by the partial pair ratio gives a
meromorphic continuation of the restricted integral. -/
theorem partialNormalizedAdjacentSwapValue_extends_restrictedIntegral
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
    (hφ : IsBlockSection hm T φ) (hsph : IsBlockSphericalSectionOutside hm T S φ)
    {L M : ℂ → ℂ} (hL : IsPartialPairLFunction D D' hD hD' L) (hM : Meromorphic M)
    (s : ℂ → Fin k → ℂ) (hs : ∀ z, s z i₀ - s z i₁ = z)
    (hline : ∃ τ : ℝ, ∀ z : ℂ, τ < z.re → M z = adjacentSwapCompactIntegral hm j h iU jV φ l (s z)) :
    Meromorphic (partialNormalizedBlockSwapValue L M) ∧
      ∃ σ : ℝ,
        DifferentiableOn ℂ (adjacentSwapBlockSectionRestrictedIntegral hm j h φ l.val S)
          {z | σ < z.re} ∧
        ∀ z : ℂ, σ < z.re → partialNormalizedBlockSwapValue L M z =
          adjacentSwapBlockSectionRestrictedIntegral hm j h φ l.val S z := by
  obtain ⟨τ, hτ⟩ := hline
  obtain ⟨σ₀, hσ₀⟩ :=
    intertwiningIntegral_adjacentSwap_eq_partialBlockSwapScalar_mul_in_halfPlane
      hm j h iU jV hU hV hUu l hD hD' Dd hDd hφ hsph
  have hfact (z : ℂ) (hz : max τ σ₀ < z.re) :
      M z = partialBlockSwapScalar D D' hD hD' z *
        adjacentSwapBlockSectionRestrictedIntegral hm j h φ l.val S z := by
    have hdiff : σ₀ < (s z i₀ - s z i₁).re := by
      rw [hs z]
      exact (le_max_right τ σ₀).trans_lt hz
    rw [hτ z ((le_max_left τ σ₀).trans_lt hz), adjacentSwapCompactIntegral,
      (hσ₀ (s z) hdiff).2, hs z]
  obtain ⟨σ₁, hσ₁⟩ := exists_partialNormalizedBlockSwapValue_eq hL hfact
  obtain ⟨σ₂, hσ₂⟩ := exists_differentiableOn_adjacentSwapBlockSectionRestrictedIntegral hm j h l S hφ
  exact ⟨meromorphic_partialNormalizedBlockSwapValue (meromorphicOn_univ.mp hL.1) hM,
    max σ₁ σ₂, hσ₂.mono (fun _ hz => (le_max_right σ₁ σ₂).trans_lt hz),
    fun z hz => hσ₁ z ((le_max_left σ₁ σ₂).trans_lt hz)⟩

end Langlands.Global.GeneralLinearIntertwiningLevi
