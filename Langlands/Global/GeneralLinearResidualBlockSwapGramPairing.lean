import Langlands.Global.GeneralLinearResidualBlockSwapWeylTerm
import Langlands.Global.GeneralLinearResidualBlockSwapGramLine
import Langlands.Global.GeneralLinearResidualBlockSwapPairingPoleProfile
import Langlands.Global.AdelicIntertwiningAutomorphyProof
import Langlands.Global.AdelicCuspidalInducingLeviSlices
import Langlands.Global.AdelicEisensteinRegularUniquenessReduction
import Langlands.Global.AdelicCuspidalProjectionDecompositionProof

/-! # The norm-one Levi pairing in the two-block Gram formula

The compact-height Gram pairing at the block-swap Weyl class is the
norm-one Levi pairing of the ordinary two-block line operator. On a
sufficiently far right half-plane its output is automorphic, and the
compact slices of a cuspidal test are Levi cusp forms. This gives
absolute integrability and lets the pole profile pass to the pairing.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  isMaximalCompactSubgroup_levi)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "K" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G))
  (standardCompactPoints F N)
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "Q" => StandardParabolicFamily.P (family F N) J
local notation "O" => blockSwapIntertwiningOperatorOnLine F r t
local notation "w" => blockSwapPoint (F := F) (hab_blockSwap r t)
local notation "W" => blockSwapIntertwiningLineSpan F r t

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
private local instance : Mono (CommGroupScheme.groupHom ((fam).f I)).hom.hom.left :=
  ((fam).rootPresentation I).mono_groupHom_f

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

/-- The norm-one Levi pairing at the block-swap Weyl class, as a scalar function on
the spectral line. -/
def blockSwapLeviPairingOnLine (φ : AdelicGL F N → ℂ) (test : A → ℂ) (k : A) (z : ℂ) : ℂ :=
  (fam).inducingLeviPairingAt J (O φ z) test k

set_option maxHeartbeats 700000 in
/-- On the initial vertical contour, the Levi pairing in the Gram formula at the
block-swap class is the pairing of the ordinary line operator. -/
theorem blockSwapLeviPairingOnLine_eq_family
    (n : normalizerPoints (fam).i)
    (hn : (QuotientGroup.mk n : relativeWeylGroup (fam).i) = (blockSwapMatchingWeylIndex F r t).val)
    (c : (fam).M J ⟶ (fam).M I) (ret : Q ⟶ (fam).M J)
    (hw : IsWeylConjugation ((fam).p I) ((fam).l I) ((fam).p J) ((fam).l J) n.val c)
    (hret : (fam).l J ≫ ret = 𝟙 ((fam).M J))
    (φ : AdelicGL F N → ℂ)
    (hφ : IsLeftInvariantUnder F G
      (parabolicQuotientSubgroup F ((fam).p I) ((fam).iU I) ((fam).l I))
      (blockSwapSchemeSection F r t φ))
    (test : A → ℂ) (k : A) (σ x : Fin 1 → ℝ) :
    (fam).inducingLeviPairingAt J
      ((isIwasawaCompact_p_blockIndex F N B).intertwiningOperator
        (isIwasawaCompact_p_blockIndex F N C) ((fam).iU I) ((fam).l I) ((fam).iU J)
        c ret n.val (blockSwapSchemeSection F r t φ)
        (realToComplexParameter P (blockSwapLineCoordinates F r t σ) +
          imaginaryParameter F P (((2 * Real.pi) • blockSwapLineCoordinates F r t) x))) test k =
      blockSwapLeviPairingOnLine F r t φ test k
        ((σ 0 : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * Complex.I) := by
  rw [blockSwapLineCoordinates_vertical F r t,
    blockSwapIntertwiningOperatorOnLine_eq_family_of_class F r t n hn c ret hw hret φ hφ]
  rfl

/-- The operator pole profile restricts to any smaller right half-plane. -/
theorem HasBlockSwapIntertwiningLinePoleProfile.of_le
    {φ : AdelicGL F N → ℂ} {σ s : ℝ} {cond : Prop}
    (hp : HasBlockSwapIntertwiningLinePoleProfile F r t φ σ cond) (hle : σ ≤ s) :
    HasBlockSwapIntertwiningLinePoleProfile F r t φ s cond := by
  let j : W φ s →ₗ[ℂ] W φ σ :=
    Submodule.inclusion (blockSwapIntertwiningLineSpan_anti F r t φ hle)
  obtain ⟨b, hb⟩ := j.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (Submodule.inclusion_injective _))
  intro f ℓ hf
  let g (z : ℂ) : ℂ := if hz : σ < z.re then
    (ℓ.comp b) ⟨O φ z, blockSwapIntertwiningOperatorOnLine_mem_span F r t hz⟩ else 0
  have hg := hp g (ℓ.comp b) (fun z hz => dite_eq_left hz)
  apply hg.congr_right (σ := s)
  intro z hz
  simp only [g, dite_eq_left (hle.trans_lt hz), hf z hz]
  have hbj (u : W φ s) : b (j u) = u := LinearMap.ext_iff.mp hb u
  let u : W φ s := ⟨O φ z, blockSwapIntertwiningOperatorOnLine_mem_span F r t hz⟩
  change ℓ (b (j u)) = ℓ u
  exact congrArg ℓ (hbj u)

section Convergence

set_option maxHeartbeats 2000000

/-- A standard-family inducing section has an automorphic intertwining output
on the target parabolic quotient on a sufficiently far right half-plane. -/
theorem exists_isAutomorphicOn_blockSwapIntertwiningOperatorOnLine
    [Fintype (relativeWeylGroup (fam).i)] {d nρ : ℕ}
    (rho : MatrixRepresentation G (Fin nρ)) (hsmooth : SmoothOfRelativeDimension d (G).X.hom)
    (hrho : IsClosedSubgroup rho) {φ : AdelicGL F N → ℂ}
    (hφ : (fam).IsAutomorphicOn hsmooth Kinf rho I (blockSwapSchemeSection F r t φ)) :
    ∃ σ : ℝ, ∀ z : ℂ, σ < z.re → (fam).IsAutomorphicOn hsmooth Kinf rho J (O φ z) := by
  obtain ⟨c, ret, hw, hret, hop⟩ := exists_blockSwapIntertwiningOperatorOnLine_eq_family F r t
  have hKmax := standardCompactPoints_isMaximalCompact F N
  obtain ⟨R, _, _, hR⟩ := intertwiningUniformAutomorphy F G P ((fam).M I) ((fam).U I)
    Q ((fam).M J) ((fam).U J) ((fam).A I) ((fam).p I) ((fam).iU I) ((fam).l I) ((fam).a I)
    ((fam).rootPresentation I) ((fam).isCompatible I).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 ((fam).p J) ((fam).iU J) ((fam).l J) ret w c
    (fam).connectedReductive ((fam).isUnipotentRadical I) ((fam).isCompatible J).parabolic
    ((fam).isUnipotentRadical J) ((fam).isCompatible J).levi
    ((fam).isIso_subgroupMultiplication_levi_radical J) hret hw K
    (isIwasawaCompact_p_blockIndex F N B) (isIwasawaCompact_p_blockIndex F N C)
    rho hsmooth (adelicDifferentialCommutator_of_smooth F G hsmooth)
    (blockSwapSchemeSection F r t φ) hKmax hrho hφ
  obtain ⟨σ, hσ⟩ := exists_isRegularParameter_blockSwapLineFamilyParameter F r t R
  refine ⟨σ, fun z hz => ?_⟩
  rw [← hop φ z]
  exact (hR _ (hσ z hz)).1

/-- The block-swap output pairs absolutely with every compact Levi slice of a
cuspidal target section on a sufficiently far right half-plane. -/
theorem exists_integrable_blockSwapLeviPairingOnLine
    [Fintype (relativeWeylGroup (fam).i)] {d nρ : ℕ}
    (rho : MatrixRepresentation G (Fin nρ)) (hsmooth : SmoothOfRelativeDimension d (G).X.hom)
    (hrho : IsClosedSubgroup rho) {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    (hφ : (fam).IsAutomorphicOn hsmooth Kinf rho I (blockSwapSchemeSection F r t φ))
    (hψ : (fam).IsAutomorphicOn hsmooth Kinf rho J test)
    (hψcusp : (fam).IsCuspidalAlong J test) :
    ∃ σ : ℝ, ∀ z : ℂ, σ < z.re → ∀ k : K,
      Integrable ((fam).leviPairingIntegrand J (O φ z) k.val ((fam).leviFibre J test k.val))
        (normOneRationalQuotientHaarMeasure F ((fam).M J)) := by
  obtain ⟨σ, hσ⟩ :=
    exists_isAutomorphicOn_blockSwapIntertwiningOperatorOnLine F r t rho hsmooth hrho hφ
  let hKmax := standardCompactPoints_isMaximalCompact F N
  refine ⟨σ, fun z hz k => ?_⟩
  have htest := (fam).isLeviCuspForm_inducingCompactSlice J hKmax rho hsmooth hrho hψ hψcusp k
  exact (fam).integrable_leviPairingIntegrand_of_isAutomorphicOn
    cuspidalProjectionDecomposition K hKmax (isIwasawaCompact_p F N (fam).bot)
    (isMaximalCompactSubgroup_levi F N) rho hsmooth hrho J (hσ z hz) htest k.val

set_option maxHeartbeats 4000000 in
/-- The Gram pairing has the operator's meromorphic pole profile whenever the test is
cuspidal along the target parabolic. -/
theorem blockSwapLeviPairingOnLine_hasContinuationWithPoleProfile
    [Fintype (relativeWeylGroup (fam).i)] {d nρ : ℕ}
    (rho : MatrixRepresentation G (Fin nρ)) (hsmooth : SmoothOfRelativeDimension d (G).X.hom)
    (hrho : IsClosedSubgroup rho) {φ : AdelicGL F N → ℂ} {test : A → ℂ}
    {σ : ℝ} {cond : Prop} (hp : HasBlockSwapIntertwiningLinePoleProfile F r t φ σ cond)
    (hφ : (fam).IsAutomorphicOn hsmooth Kinf rho I (blockSwapSchemeSection F r t φ))
    (hψ : (fam).IsAutomorphicOn hsmooth Kinf rho J test)
    (hψcusp : (fam).IsCuspidalAlong J test) (k : K) :
    HasContinuationWithPoleProfile (blockSwapLeviPairingOnLine F r t φ test k.val) cond := by
  obtain ⟨τ, hτ⟩ := exists_integrable_blockSwapLeviPairingOnLine F r t rho hsmooth hrho hφ hψ hψcusp
  let s := max σ τ
  have hs : HasBlockSwapIntertwiningLinePoleProfile F r t φ s cond :=
    HasBlockSwapIntertwiningLinePoleProfile.of_le F r t hp (le_max_left σ τ)
  exact HasBlockSwapIntertwiningLinePoleProfile.inducingLeviPairingAt r t F hs (fam) J test k.val
    (fun z hz => hτ z ((le_max_right σ τ).trans_lt hz) k)

end Convergence

end Langlands.Global.GeneralLinearResidual
