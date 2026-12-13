import Langlands.Global.GeneralLinearResidualBlockSwapRightContourBound
import Langlands.Global.AdelicSquareIntegrableInducedNormOne

/-! # The compact-averaged two-block pairing -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p_blockIndex)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "K" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "M" => StandardParabolicFamily.M (family F N) J
local notation "Q₁" => NormOneRationalQuotient F M
local notation "dM" => normOneRationalQuotientHaarMeasure F M
local notation "dK" => compactHaarProbability F G K
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N C))
local notation "O" => blockSwapIntertwiningOperatorOnLine F r t

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The norm-one Levi pairing on the block-swap line, averaged over the
standard maximal compact subgroup with its probability Haar measure. -/
def blockSwapCompactLeviPairingOnLine (φ : AdelicGL F N → ℂ) (test : A → ℂ) (z : ℂ) : ℂ :=
  ∫ k, blockSwapLeviPairingOnLine F r t φ test k.val z ∂dK

local notation "leviMap" => AdelicGroupPoints.map F M G
  (StandardParabolicFamily.l (family F N) J ≫ StandardParabolicFamily.p (family F N) J)

private def compactLeviPoint (y : K × Q₁) : A := leviMap y.2.out.val * y.1.val

set_option maxHeartbeats 1500000 in
private theorem continuous_compactLeviPairingIntegrand {f test : A → ℂ}
    (hf : Continuous f) (htest : Continuous test)
    (hfi : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p J) ((fam).iU J) ((fam).l J)) f)
    (hti : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p J) ((fam).iU J) ((fam).l J)) test) :
    Continuous (fun y : K × Q₁ =>
      f (compactLeviPoint F r t y) * conj (test (compactLeviPoint F r t y))) := by
  let a (k : K) (m : normOneSubgroup F M) : A := leviMap m.val * k.val
  let H (k : K) (m : normOneSubgroup F M) := f (a k m) * conj (test (a k m))
  have ha : Continuous (fun y : K × normOneSubgroup F M => a y.1 y.2) :=
    ((leviMap).continuous.comp (continuous_subtype_val.comp continuous_snd)).mul
      (continuous_subtype_val.comp continuous_fst)
  have hH : Continuous (fun y : K × normOneSubgroup F M => H y.1 y.2) :=
    (hf.comp ha).mul (Complex.continuous_conj.comp (htest.comp ha))
  refine LeftCosetSpace.continuous_out_of_invariant (rationalNormOneSubgroup F M) H hH ?_
  intro k b hb m
  obtain ⟨q, hq⟩ := hb
  have hq' : rational F M q = b.val := congrArg Subtype.val hq
  have he : a k (b * m) = leviMap (rational F M q) * a k m := by
    simp only [a, Subgroup.coe_mul, map_mul, mul_assoc, hq']
  simp only [H, he, (fam).leviRational_mul_of_parabolicInvariant J hfi q,
    (fam).leviRational_mul_of_parabolicInvariant J hti q]

set_option maxHeartbeats 2700000 in
/-- The compact-times-Levi pairing integrand is absolutely integrable on a
sufficiently far right half-plane. -/
theorem exists_integrable_blockSwapCompactLeviPairingIntegrand
    [Fintype (relativeWeylGroup (fam).i)] {d nρ : ℕ}
    (rho : MatrixRepresentation G (Fin nρ)) (hN : 0 < nρ)
    (hsmooth : SmoothOfRelativeDimension d (G).X.hom) (hρ : IsClosedSubgroup rho)
    {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    (hφ : (fam).IsAutomorphicOn hsmooth Kinf rho I (blockSwapSchemeSection F r t φ))
    (hψ : (fam).IsAutomorphicOn hsmooth Kinf rho J test)
    (hψcusp : (fam).IsCuspidalAlong J test) :
    ∃ a : ℝ, ∀ z : ℂ, a < z.re →
      Integrable (fun y : K × Q₁ =>
        (fam).leviPairingIntegrand J (O φ z) y.1.val ((fam).leviFibre J test y.1.val) y.2)
        ((dK).prod dM) := by
  let : IsFiniteMeasure dM :=
    connectedReductiveFiniteVolume F M ((fam).isCompatible J).levi.isConnectedReductive
  obtain ⟨a, ha⟩ :=
    exists_hasUniformBlockSwapRightLineIntegrandBound F r t rho hN hsmooth hρ hφ hψ hψcusp
  obtain ⟨b, hb⟩ :=
    exists_isAutomorphicOn_blockSwapIntertwiningOperatorOnLine F r t rho hsmooth hρ hφ
  refine ⟨max a b, fun z hz => ?_⟩
  obtain ⟨D, _, hD⟩ := ha z.re ((le_max_left a b).trans_lt hz)
  have hO := hb z ((le_max_right a b).trans_lt hz)
  have hcont := continuous_compactLeviPairingIntegrand F r t hO.2.1.1 hψ.2.1.1 hO.1 hψ.1
  refine (integrable_const D).mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
  simpa only [Complex.re_add_im] using hD z.im y.1 y.2

set_option maxHeartbeats 2200000 in
/-- Averaging over the compact subgroup preserves the block-swap pole profile. -/
theorem blockSwapCompactLeviPairingOnLine_hasContinuationWithPoleProfile
    [Fintype (relativeWeylGroup (fam).i)] {d nρ : ℕ}
    (rho : MatrixRepresentation G (Fin nρ)) (hN : 0 < nρ)
    (hsmooth : SmoothOfRelativeDimension d (G).X.hom) (hρ : IsClosedSubgroup rho)
    {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    {σ : ℝ} {cond : Prop} (hp : HasBlockSwapIntertwiningLinePoleProfile F r t φ σ cond)
    (hφ : (fam).IsAutomorphicOn hsmooth Kinf rho I (blockSwapSchemeSection F r t φ))
    (hψ : (fam).IsAutomorphicOn hsmooth Kinf rho J test)
    (hψcusp : (fam).IsCuspidalAlong J test) :
    HasContinuationWithPoleProfile (blockSwapCompactLeviPairingOnLine F r t φ test) cond := by
  let : IsFiniteMeasure dM :=
    connectedReductiveFiniteVolume F M ((fam).isCompatible J).levi.isConnectedReductive
  obtain ⟨a, ha⟩ :=
    exists_integrable_blockSwapCompactLeviPairingIntegrand F r t rho hN hsmooth hρ hφ hψ hψcusp
  let s := max σ a
  have hs : HasBlockSwapIntertwiningLinePoleProfile F r t φ s cond :=
    HasBlockSwapIntertwiningLinePoleProfile.of_le F r t hp (le_max_left σ a)
  have hprod := HasBlockSwapIntertwiningLinePoleProfile.integral F r t hs ((dK).prod dM)
    (compactLeviPoint F r t) (fun y => conj (test (compactLeviPoint F r t y)))
    (fun z hz => ha z ((le_max_right σ a).trans_lt hz))
  apply hprod.congr_right (σ := s)
  intro z hz
  exact integral_prod _ (ha z ((le_max_right σ a).trans_lt hz))

set_option maxHeartbeats 1800000 in
/-- The compact average is uniformly bounded along each sufficiently far
right vertical line. -/
theorem exists_blockSwapCompactLeviPairingOnLine_norm_le
    [Fintype (relativeWeylGroup (fam).i)] {d nρ : ℕ}
    (rho : MatrixRepresentation G (Fin nρ)) (hN : 0 < nρ)
    (hsmooth : SmoothOfRelativeDimension d (G).X.hom) (hρ : IsClosedSubgroup rho)
    {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    (hφ : (fam).IsAutomorphicOn hsmooth Kinf rho I (blockSwapSchemeSection F r t φ))
    (hψ : (fam).IsAutomorphicOn hsmooth Kinf rho J test)
    (hψcusp : (fam).IsCuspidalAlong J test) :
    ∃ a₀ : ℝ, ∀ a : ℝ, a₀ < a → ∃ D : ℝ, 0 ≤ D ∧ ∀ y : ℝ,
      ‖blockSwapCompactLeviPairingOnLine F r t φ test ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ D := by
  obtain ⟨a₀, ha₀⟩ := exists_hasUniformBlockSwapRightLineBound F r t rho hN hsmooth hρ hφ hψ hψcusp
  refine ⟨a₀, fun a ha => ?_⟩
  obtain ⟨D, hD, hbound⟩ := ha₀ a ha
  refine ⟨D, hD, fun y => ?_⟩
  unfold blockSwapCompactLeviPairingOnLine
  have hb : ∀ᵐ k : K ∂dK, ‖blockSwapLeviPairingOnLine F r t φ test k.val
      ((a : ℂ) + (y : ℂ) * Complex.I)‖ ≤ D := Filter.Eventually.of_forall (hbound y)
  simpa only [probReal_univ, mul_one] using norm_integral_le_of_norm_le_const hb

end Langlands.Global.GeneralLinearResidual
