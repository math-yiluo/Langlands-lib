import Langlands.Global.GeneralLinearResidualBlockSwapSourceGram
import Langlands.Global.GeneralLinearResidualBlockSwapPacketClasses

/-! # The shifted diagonal Gram formula for equal blocks -/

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

/-- The direction in the source coordinates after rescaling the target profile. -/
def blockSwapRescaledDirection {b : ℕ} (a : ℝ) (D : Fin b → Fin 1 → ℝ) (w : Fin b) (j : Fin 1) : ℝ :=
  a⁻¹ * D w j

private theorem weight_rescale {a : ℝ} (ha : a ≠ 0) (f : V[1] → ℂ) (d : Fin 1 → ℝ) (z : ℂ) :
    blockSwapContourWeight f (rescaleHeightProfile a f) (fun j => (d j : ℂ)) z =
      (|a⁻¹| : ℝ) * blockSwapContourWeight f f (fun j => ((a⁻¹ * d j : ℝ) : ℂ)) z := by
  have he := compactHeightLaplace_rescale a (fun x => conj (f x))
    (fun j => -(z * ((a⁻¹ * d j : ℝ) : ℂ)))
  have heq : (fun j => (a : ℂ) * -(z * ((a⁻¹ * d j : ℝ) : ℂ))) =
      (fun j => -(z * (d j : ℂ))) := by
    funext j
    rw [Complex.ofReal_mul, Complex.ofReal_inv, mul_neg, mul_left_comm,
      mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr ha)]
  rw [heq, pow_one, Complex.real_smul] at he
  unfold blockSwapContourWeight
  rw [mul_left_comm (↑|a⁻¹| : ℂ)]
  exact congrArg (compactHeightLaplace f (fun _ => z) * ·) he

private theorem axis_rescale {b : ℕ} (i : Fin b) {a : ℝ} (ha : a ≠ 0) (D : Fin b → Fin 1 → ℝ)
    (M : ℂ → ℂ) (c : ℂ) (f : V[1] → ℂ) (w : Fin b) (x : H) :
    blockSwapImaginaryIntegrand i D M c f (rescaleHeightProfile a f) w x =
      (|a⁻¹| : ℝ) * blockSwapImaginaryIntegrand i (blockSwapRescaledDirection a D) M c f f w x := by
  simp only [blockSwapImaginaryIntegrand, blockSwapGramLineValue, Pi.mul_apply, weight_rescale ha,
    blockSwapRescaledDirection, map_mul, Complex.conj_ofReal, mul_assoc]

private theorem rescale_shift {b : ℕ} (i : Fin b) {a : ℝ} (ha : a ≠ 0) (D : Fin b → Fin 1 → ℝ)
    (M : ℂ → ℂ) (c d : ℂ) (f : V[1] → ℂ) :
    d * ((∑ w, ∫ x, blockSwapImaginaryIntegrand i D M c f (rescaleHeightProfile a f) w x) +
      conj (blockSwapContourWeight f (rescaleHeightProfile a f) (fun j => (D i j : ℂ)) 1 *
        rightHalfPlanePoleNumerator M 1)) =
    (d * (|a⁻¹| : ℝ)) * (∑ w, ∫ x, blockSwapImaginaryIntegrand i (blockSwapRescaledDirection a D)
      M c f f w x) + (d * (|a⁻¹| : ℝ)) * conj (blockSwapContourWeight f f
        (fun j => (blockSwapRescaledDirection a D i j : ℂ)) 1 * rightHalfPlanePoleNumerator M 1) := by
  simp only [axis_rescale i ha, integral_const_mul, ← Finset.mul_sum, weight_rescale ha,
    blockSwapRescaledDirection, map_mul, Complex.conj_ofReal, mul_assoc, mul_add]

open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
/-- The norm integral of the source packet is the imaginary sum plus the
single swap residue. After absorbing the chart scale the same profile occurs
on both sides of each weight. -/
theorem exists_blockSwapSourceGram_shift [CompactSpace (AdeleQuotient F)]
    [Fintype (relativeWeylGroup (fam).i)] (hrt : r = t)
    {T : Automorphic.CuspidalOperatorRealization F r}
    {T' : Automorphic.CuspidalOperatorRealization F t}
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hcφ : (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ))
    (hsφ : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) (blockSwapSchemeSection F r t φ))
    {s : ℝ} {cond : Prop} (hp : HasBlockSwapIntertwiningLinePoleProfile F r t φ s cond)
    (hq : ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g)) :
    let ψ := blockSwapSchemeSection F r t φ
    ∃ (b : ℕ) (i : Fin b) (D : Fin b → Fin 1 → ℝ) (d₀ : ℂ) (M : ℂ → ℂ) (u R : ℝ),
      d₀ ≠ 0 ∧ HasBlockSwapGramShift (blockSwapCompactLeviPairingOnLine F r t φ ψ) M cond u ∧
      ∀ σ : H, R < σ 0 → ∀ f : smoothHeightProfiles,
        Integrable (blockSwapSourceGram F r t ψ σ f.val) dG ∧
        (∫ q, blockSwapSourceGram F r t ψ σ f.val q ∂dG) =
          d₀ * (∑ w, ∫ x, blockSwapImaginaryIntegrand i D M (blockSwapIdentityPairing F r t φ ψ)
            f.val f.val w x) + d₀ * conj (blockSwapContourWeight f.val f.val
              (fun j => (D i j : ℂ)) 1 * rightHalfPlanePoleNumerator M 1) := by
  intro ψ
  have hC := blockSwapTargetShape_eq_source_of_eq r t hrt
  have hIJ : I = J := congrArg (blockIndex F N) hC.symm
  let roots := GeneralLinearStandardFamily.relativeSimpleRootsEquivFinOne F C (by rw [hC]; rfl)
  have hsrc := isAutomorphicOn_blockSwapSchemeSection F r t hφ hs
  have ht : (fam).IsAutomorphicOn hs Kinf std J ψ := hIJ ▸ hsrc
  have hc : (fam).IsCuspidalAlong J ψ := hIJ ▸ hcφ
  obtain ⟨b, e, n, c, ret, a, R, cJ, ha, hcJ, hn, hw, hr, hgram⟩ :=
    exists_blockSwapSourceGram F r t C hC hs ψ hsrc hcφ hsφ roots
  obtain ⟨M, u, hM⟩ := exists_blockSwapCompactLeviPairingOnLine_gramShift F r t
    hT hT' hφ hs ht hc hp hq
  obtain ⟨v, hv⟩ := exists_hasGramLineInterchange_blockSwapLeviPairingOnLine F r t hφ hs ht hc hp
  let i := e.symm (blockSwapMatchingWeylIndex F r t)
  let D (w : Fin b) (j : Fin 1) := blockSwapWeylDirection F r t (c w) (ret w) (roots j)
  refine ⟨b, i, blockSwapRescaledDirection a D, (cJ : ℂ) * (|a⁻¹| : ℝ), M, u, max R (max u v),
    mul_ne_zero (by exact_mod_cast hcJ.ne') (by exact_mod_cast abs_ne_zero.mpr (inv_ne_zero ha)), hM, ?_⟩
  intro σ hσ f
  obtain ⟨hR, huv⟩ := max_lt_iff.mp hσ
  obtain ⟨hu, hvσ⟩ := max_lt_iff.mp huv
  have hg := hgram σ hR f
  have hshift := blockSwapGramWeylSum_shift F r t hs hsrc hcφ ht hc e n c ret hn hw hr
    roots (cJ : ℂ) f.property.1 f.property.2 (contDiff_rescaleHeightProfile a f.property.1)
    (hasCompactSupport_rescaleHeightProfile ha f.property.2) (hv _ hvσ) hM hu
  exact ⟨hg.1, hg.2.trans (hshift.trans (rescale_shift i ha D M
    (blockSwapIdentityPairing F r t φ ψ) (cJ : ℂ) f.val))⟩

end Langlands.Global.GeneralLinearResidual
