import Langlands.Analysis.GramCoordinate
import Langlands.Global.GeneralLinearResidualBlockSwapQuotientPairing

/-! # The two-block contour shift in Gram coordinates -/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology
set_option autoImplicit false

namespace Langlands.Global.CuspidalPairEisenstein

open Langlands.Analysis

local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)

variable {f M : ℂ → ℂ} {cond : Prop} {σ : ℝ}

/-- The Gram line decomposition includes absolute integrability on both lines
and vanishing of the residue outside the pole condition. -/
def HasBlockSwapGramShift (f M : ℂ → ℂ) (cond : Prop) (σ : ℝ) : Prop :=
  IsBoundedContourContinuation f M cond σ ∧
  (¬ cond → rightHalfPlanePoleNumerator M 1 = 0) ∧
  ∀ a : ℝ, σ < a → ∀ {n : ℕ} {source : V[1] → ℂ} {target : V[n] → ℂ},
    ContDiff ℝ (⊤ : ℕ∞) source → HasCompactSupport source →
    ContDiff ℝ (⊤ : ℕ∞) target → HasCompactSupport target → ∀ d : Fin n → ℝ,
    let W := blockSwapContourWeight source target (fun j => (d j : ℂ))
    Integrable (blockSwapGramLineValue (W * f) a) ∧
      Integrable (blockSwapGramLineValue (W * M) 0) ∧
      (∫ x, blockSwapGramLineValue (W * f) a x) =
        (∫ x, blockSwapGramLineValue (W * M) 0 x) + conj (W 1 * rightHalfPlanePoleNumerator M 1)

/-- With the Gram normalization the residue contributes exactly the conjugate
of the weight times the residue, with no additional scalar. -/
theorem IsBoundedContourContinuation.gramLine_shift
    (h : IsBoundedContourContinuation f M cond σ) (hg : HasRightQuotientContinuation f) :
    HasBlockSwapGramShift f M cond σ := by
  refine ⟨h, h.2.2.1.numerator_one_eq_zero h.2.1, ?_⟩
  intro a ha n source target hs hss ht hts d W
  have hshift := h.verticalLineIntegral_shift_of_quotient ha hg hs hss ht hts d
  obtain ⟨-, hm, -, he, ⟨B, hB⟩, hr⟩ := h
  obtain ⟨D, hD⟩ := hr a ha
  have hW : Continuous W :=
    (differentiable_blockSwapContourWeight hs.continuous hss ht.continuous hts _).continuous
  obtain ⟨C, hC, hdec⟩ := blockSwapContourWeight_uniform_decay hs hss ht hts d 0 0 2
  refine ⟨?_, integrable_blockSwapGramLineValue hm (fun z hz => (hB z hz).2) hW hC hdec,
    gramLine_shift_of_integral hshift⟩
  · have hline : blockSwapGramLineValue (W * f) a = blockSwapGramLineValue (W * M) a := by
      funext x
      simp only [blockSwapGramLineValue, Pi.mul_apply]
      rw [he ((a : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * I) (by simpa using ha)]
    rw [hline]
    obtain ⟨Ca, hCa, hdeca⟩ := blockSwapContourWeight_uniform_decay hs hss ht hts d a a 2
    exact integrable_blockSwapGramLineValue hm hD hW hCa hdeca

end Langlands.Global.CuspidalPairEisenstein

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "K₀" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K₀
local notation "fam" => family F N
local notation "J" => blockIndex F N C

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜

open Langlands.Analysis

set_option maxHeartbeats 2600000 in
/-- The operator pole profile and the pointwise quotient continuations give
an absolutely convergent Gram shift for the compact Levi pairing. -/
theorem exists_blockSwapCompactLeviPairingOnLine_gramShift
    [CompactSpace (AdeleQuotient F)] [Fintype (relativeWeylGroup (fam).i)]
    {T : Automorphic.CuspidalOperatorRealization F r}
    {T' : Automorphic.CuspidalOperatorRealization F t}
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    {test : A → ℂ} (ht : (fam).IsAutomorphicOn hs Kinf std J test)
    (hc : (fam).IsCuspidalAlong J test) {s : ℝ} {cond : Prop}
    (hp : HasBlockSwapIntertwiningLinePoleProfile F r t φ s cond)
    (hq : ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g)) :
    ∃ (M : ℂ → ℂ) (σ : ℝ), HasBlockSwapGramShift
      (blockSwapCompactLeviPairingOnLine F r t φ test) M cond σ := by
  obtain ⟨M, σ, hM⟩ := exists_blockSwapCompactLeviPairingOnLine_boundedContour F r t
    hT hT' hφ hs ht hc hp
  have hρ : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hsrc := isAutomorphicOn_blockSwapSchemeSection F r t hφ hs
  exact ⟨M, σ, hM.gramLine_shift (blockSwapCompactLeviPairingOnLine_hasRightQuotientContinuation
    F r t std (by omega) hs hρ hφ hsrc ht hc hq)⟩

end Langlands.Global.GeneralLinearResidual
