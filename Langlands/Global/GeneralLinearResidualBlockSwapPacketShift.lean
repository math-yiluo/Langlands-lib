import Langlands.Global.GeneralLinearResidualBlockSwapGramWeylSum
import Langlands.Global.AdelicCompactHeightWavePacketGramCoordinates
import Langlands.Global.AdelicRelativeRegularParameters

/-! # The shifted Gram formula for two-block compact-height wave packets -/

noncomputable section

open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B
local notation "J" => blockIndex F N C
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "Q" => StandardParabolicFamily.P (family F N) J

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "K" => standardCompactPoints F N
local notation "dK" => compactHaarProbability F G K
  (IsIwasawaCompact.isCompact (isIwasawaCompact_p_blockIndex F N C))
local notation "H" => (Fin 1 → ℝ)
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "E" => blockSwapLineCoordinates F r t
local notation "hI₀" => isIwasawaCompact_p_blockIndex F N B
local notation "hJ₀" => isIwasawaCompact_p_blockIndex F N C

open GeneralLinearStandardFamily (isMaximalCompactSubgroup_levi)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

/-- The product integrated in the two-block packet Gram formula. The source
uses the first-block direction and is the conjugated factor. -/
def blockSwapPacketGramIntegrand (φ : AdelicGL F N → ℂ) (test : A → ℂ)
    {m : ℕ} (eJ : (Fin m → ℝ) →ₗ[ℝ] RealCharacterParameter F Q)
    (σ : H) (τ : Fin m → ℝ) (source : V[1] → ℂ) (target : V[m] → ℂ)
    (q : NormOneRationalQuotient F G) : ℂ :=
  (hJ₀).compactHeightWavePacket test eJ τ target q.out.val *
    conj ((hI₀).compactHeightWavePacket (blockSwapSchemeSection F r t φ) E σ source q.out.val)

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 4096 in
/-- A common target contour and spectral decomposition for all pairs of smooth
compactly supported profiles and all sufficiently far right source contours. -/
theorem exists_blockSwapPacketGramIntegrand_shift
    [CompactSpace (AdeleQuotient F)] [Fintype (relativeWeylGroup (fam).i)]
    {T : Automorphic.CuspidalOperatorRealization F r}
    {T' : Automorphic.CuspidalOperatorRealization F t}
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    {test : A → ℂ} (ht : (fam).IsAutomorphicOn hs Kinf std J test)
    (hcφ : (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ))
    (hc : (fam).IsCuspidalAlong J test)
    (hsφ : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) (blockSwapSchemeSection F r t φ))
    (hst : IsSplitComponentEquivariant ((fam).p J) ((fam).l J) test)
    {s : ℝ} {cond : Prop} (hp : HasBlockSwapIntertwiningLinePoleProfile F r t φ s cond)
    (hq : ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g))
    {m : ℕ} (roots : Fin m ≃ (fam).relativeSimpleRoots J) :
    ∃ (eJ : (Fin m → ℝ) →ₗ[ℝ] RealCharacterParameter F Q) (τ : Fin m → ℝ)
      (b : ℕ) (e : Fin b ≃ (fam).LeviMatchingWeylIndex I J) (D : Fin b → Fin m → ℝ)
      (cJ : ℝ≥0) (M : ℂ → ℂ) (u R : ℝ), 0 < cJ ∧
      (∀ y, eJ y ∈ relativeParameterSpace (F := F) ((fam).p J)) ∧
      HasBlockSwapGramShift (blockSwapCompactLeviPairingOnLine F r t φ test) M cond u ∧
      ∀ σ : H, R < σ 0 → ∀ {source : V[1] → ℂ} {target : V[m] → ℂ},
        ContDiff ℝ (⊤ : ℕ∞) source → HasCompactSupport source →
        ContDiff ℝ (⊤ : ℕ∞) target → HasCompactSupport target →
        let i := e.symm (blockSwapMatchingWeylIndex F r t)
        let W := fun w => blockSwapContourWeight source target (fun j => (D w j : ℂ))
        let A₀ := fun w => if w = i then M else fun _ => blockSwapIdentityPairing F r t φ test
        let pair := blockSwapPacketGramIntegrand F r t φ test eJ σ τ source target
        Integrable pair dG ∧ (∫ q, pair q ∂dG) =
          (cJ : ℂ) * ((∑ w, ∫ x, blockSwapGramLineValue (W w * A₀ w) 0 x) +
            conj (W i 1 * rightHalfPlanePoleNumerator M 1)) := by
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let : ∀ L, Mono (CommGroupScheme.groupHom ((fam).f L)).hom.hom.left :=
    fun L => ((fam).rootPresentation L).mono_groupHom_f
  have hsrc := isAutomorphicOn_blockSwapSchemeSection F r t hφ hs
  obtain ⟨eJ, xJ, b, n, c, ret, RI, RJ, cJ, hrel, hdual, ⟨e, hn⟩, hw, hr, hcJ, hgram⟩ :=
    (fam).exists_integral_compactHeightWavePacketGram_coordinates I J
      (isIwasawaCompact_p F N (fam).bot) (standardCompactPoints_isMaximalCompact F N)
      (isMaximalCompactSubgroup_levi F N) std (by omega) hs hρ _ test hsrc ht hcφ hc hsφ hst E roots
  obtain ⟨y, hy, hreg⟩ := relativeRegularParameters_nonempty ((fam).rootPresentation J)
    ((fam).isCompatible J).splitComponent.isCentralSplitTorus.1.1
    (fam).maximalSplit.isSplitSubtorus.1 RJ
  obtain ⟨τ, hτ⟩ := (fam).exists_eq_of_relativeSplitDual J roots eJ xJ xJ.surjective hrel hdual y hy
  rw [← hτ] at hreg
  obtain ⟨a, ha⟩ := exists_isRegularParameter_blockSwapLineFamilyParameter F r t RI
  obtain ⟨M, u, hM⟩ := exists_blockSwapCompactLeviPairingOnLine_gramShift F r t
    hT hT' hφ hs ht hc hp hq
  obtain ⟨v, hv⟩ := exists_hasGramLineInterchange_blockSwapLeviPairingOnLine F r t hφ hs ht hc hp
  refine ⟨eJ, τ, b, e, fun w j => blockSwapWeylDirection F r t (c w) (ret w) (roots j),
    cJ, M, u, max a (max u v), hcJ, hrel, hM, ?_⟩
  intro σ hσ source target h₁ h₂ h₃ h₄
  obtain ⟨haσ, huv⟩ := max_lt_iff.mp hσ
  obtain ⟨huσ, hvσ⟩ := max_lt_iff.mp huv
  have hregI := ha (σ 0 : ℂ) (by simpa using haσ)
  have he : realToComplexParameter P (E σ) = (σ 0 : ℂ) • blockSwapLineFamilyParameter F r t := by
    simpa using blockSwapLineCoordinates_vertical F r t σ 0
  rw [← he] at hregI
  have h := hgram σ τ hregI hreg h₁ h₂ h₃ h₄
  exact ⟨h.1, h.2.trans (blockSwapGramWeylSum_shift F r t hs hsrc hcφ ht hc e n c ret hn hw hr
    roots (cJ : ℂ) h₁ h₂ h₃ h₄ (hv _ hvσ) hM huσ)⟩

end Langlands.Global.GeneralLinearResidual
