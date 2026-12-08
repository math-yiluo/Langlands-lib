import Langlands.Representation.FiniteVectorsTensor
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzLevelMultiplicity
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzUnitaryLieTransfer
import Langlands.TraceFormula.L2Factorization.MultiplicityTensorEvaluation

/-! # The real tensor factor of a Harris summand at finite level -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set
open scoped CompactlySupported Topology
open Langlands.Analysis Langlands.Archimedean Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Analysis.NormalizedAverage
open Langlands.TraceFormula.IsotypicTrace Langlands.TraceFormula.L2Factorization

namespace Langlands.Shimura.KottwitzGlobal

open KottwitzReal

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A)

set_option hygiene false in
local notation "G₁" => normOne σ
set_option hygiene false in
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
set_option hygiene false in
local notation "H" => QuotientPoints σ
set_option hygiene false in
local notation "Λ" => rationalSubgroup σ
set_option hygiene false in
local notation "Q" => LeftQuotient Λ

attribute [local instance high] Langlands.BaseChange.leftQuotientMeasurableSpace
attribute [local instance] Langlands.BaseChange.leftQuotient_borelSpace

private local instance : MeasurableSpace Gf := borel Gf
private local instance : BorelSpace Gf := ⟨rfl⟩

variable (μH : Measure (QuotientPoints σ)) (ν : Measure (LeftQuotient (rationalSubgroup σ)))
  (hν : IsCompatible (rationalSubgroup σ) μH Measure.count ν)

set_option hygiene false in
local notation "V" => Lp ℂ 2 ν
set_option hygiene false in
local notation "π" => quotientRightRegular Λ ν hν.right_invariant
set_option hygiene false in
local notation "α" => quotientRealAction σ μH ν hν

variable [T2Space (QuotientPoints σ)] [LocallyCompactSpace (QuotientPoints σ)]
  [SecondCountableTopology (QuotientPoints σ)] [DiscreteTopology (rationalSubgroup σ)]
  [μH.IsHaarMeasure] [CompactSpace (LeftQuotient (rationalSubgroup σ))]
  [SecondCountableTopology (AlgebraInvolution.FiniteAdelicPoints σ)]
  [LocallyCompactSpace (AlgebraInvolution.FiniteAdelicPoints σ)]

open scoped TensorProduct

variable (S : QuotientSpectrum σ μH ν hν) (P : S.summands) (J : OpenSubgroup Gf)
    (hJ : IsCompact (J : Set Gf))
    (μ₁ : Measure G₁) [μ₁.IsHaarMeasure] (μf : Measure Gf) [μf.IsHaarMeasure]
    (hvol : μf (J : Set Gf) = 1)
    (hμ : Measure.map (orbitProductCoordinates σ) (μ₁.prod μf) = μH)
    (W : Submodule ℂ V) [CompleteSpace W] (hWP : W ≤ P.val)
    (hW : ∀ (a : G₁), ∀ x ∈ W, α a x ∈ W)
    (hWirr : ∀ U : Submodule ℂ V, U ≤ W → IsClosed (U : Set V) →
      (∀ a, ∀ x ∈ U, α a x ∈ U) → U = ⊥ ∨ U = W)
    (w₀ : W) (hw₀ : ‖w₀‖ = 1)

set_option hygiene false in
local notation "Pj" => (P.val ⊓ quotientLevelFixed σ μH ν hν J.toSubgroup : Submodule ℂ V)
set_option hygiene false in
local notation "M" => multiplicitySpace α Pj W hW
  (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀

private local instance : CompleteSpace Pj :=
  ((S.closed P).inter (isClosed_quotientLevelFixed σ μH ν hν J.toSubgroup)).completeSpace_coe

omit [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H] [DiscreteTopology Λ]
  [μH.IsHaarMeasure] [CompactSpace Q] [SecondCountableTopology Gf] [LocallyCompactSpace Gf] in
/-- The finite-level part of an adelic summand is invariant under real translations. -/
theorem quotientLevelSummand_real_invariant (a : G₁) (x : V) (hx : x ∈ Pj) :
    α a x ∈ Pj :=
  ⟨S.invariant P ((a, 1) : H) x hx.1,
    quotientRealAction_mem_levelFixed σ μH ν hν J.toSubgroup a hx.2⟩

/-- Real right translation on the finite-level part of an adelic summand. -/
def quotientLevelSummandRealAction : G₁ →* (Pj →L[ℂ] Pj) :=
  restrictAction α Pj (quotientLevelSummand_real_invariant σ μH ν hν S P J)

/-- The level-fixed vectors of an irreducible adelic summand are the tensor of
an irreducible real subspace with its finite-dimensional level multiplicity
space. The real subspace need only lie in the adelic summand. -/
def quotientLevelSummandTensorEquiv : W ⊗[ℂ] M ≃ₗ[ℂ] Pj := by
  let hinner := inner_quotientRealAction σ μH ν hν
  have hPjc : IsClosed (Pj : Set V) :=
    (S.closed P).inter (isClosed_quotientLevelFixed σ μH ν hν J.toSubgroup)
  let : CompleteSpace P.val := (S.closed P).completeSpace_coe
  let : FiniteDimensional ℂ M := finiteDimensional_levelFixedMultiplicitySpace σ μH ν hν J hJ
    μ₁ μf hvol hμ Pj W hPjc inf_le_right hW hWirr w₀ hw₀
  let B := Set.range (fun g : Gf => π ((1, g) : H))
  have hBα : ∀ b ∈ B, ∀ a, Commute b (α a) := by
    rintro _ ⟨g, rfl⟩ a
    apply ContinuousLinearMap.ext
    exact quotientRightRegular_real_finite_comm σ μH ν hν a g
  have hBP : ∀ b ∈ B, ∀ x ∈ P.val, b x ∈ P.val := by
    rintro _ ⟨g, rfl⟩ x hx
    exact S.invariant P ((1, g) : H) x hx
  have hdense := closure_span_values α P.val W hW w₀ hw₀ B hBα hBP
    (summand_irreducible_real_finite σ μH ν hν S P) hWP
  exact multiplicityTensorEquiv α Pj W hW hinner hWirr w₀ hw₀
    (closure_span_values_of_le α P.val W hW hinner Pj inf_le_left
      (quotientLevelSummand_real_invariant σ μH ν hν S P J) hdense)

set_option hygiene false in
local notation "e" => quotientLevelSummandTensorEquiv σ μH ν hν S P J hJ μ₁ μf hvol hμ W
  hWP hW hWirr w₀ hw₀

@[simp]
theorem quotientLevelSummandTensorEquiv_tmul (w : W) (m : M) :
    e (w ⊗ₜ m) = evalAt α Pj W hW (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀ w m :=
  multiplicityTensorEvaluation_tmul α Pj W hW (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀ w m

/-- The tensor equivalence transports real translation to the real factor. -/
theorem quotientLevelSummandTensorEquiv_real (a : G₁) (z : W ⊗[ℂ] M) :
    (e ((restrictAction α W hW a).toLinearMap.rTensor M z) : V) = α a (e z) :=
  multiplicityTensorEvaluation_real α Pj W hW (inner_quotientRealAction σ μH ν hν) hWirr w₀ hw₀ a z

/-- An operator that preserves the level-fixed summand and commutes with the
real action is transported to its action on the multiplicity factor. -/
theorem quotientLevelSummandTensorEquiv_commutant (Y : V →L[ℂ] V) (Ym : M →ₗ[ℂ] M)
    (hYα : ∀ a, Commute Y (α a)) (hYj : ∀ x ∈ Pj, Y x ∈ Pj)
    (hYm : ∀ m : M, (Ym m : V) = Y m) (z : W ⊗[ℂ] M) :
    (e (Ym.lTensor W z) : V) = Y (e z) :=
  multiplicityTensorEvaluation_commutant α Pj W hW (inner_quotientRealAction σ μH ν hν)
    hWirr w₀ hw₀ Y Ym hYα hYj hYm z

section FiniteVectors

variable {K : Type*} [Group K] (κ : K →* ↥(normOne σ))

set_option hygiene false in
local notation "ρW" => (linearRepresentation (restrictAction α W hW)).comp κ
set_option hygiene false in
local notation "ρP" => (linearRepresentation (quotientLevelSummandRealAction σ μH ν hν S P J)).comp κ
set_option hygiene false in
local notation "ρ⊗" => Representation.tprod ρW (1 : Representation ℂ K M)

include hJ hvol hμ hWP in
private theorem quotientLevelSummandTensorEquiv_comp (k : K) (z : W ⊗[ℂ] M) :
    e (ρ⊗ k z) = ρP k (e z) := by
  have hr : ρ⊗ k = (restrictAction α W hW (κ k)).toLinearMap.rTensor M := by
    ext w m
    simp [Representation.tprod_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul]
  apply Subtype.ext
  rw [hr]
  exact quotientLevelSummandTensorEquiv_real σ μH ν hν S P J hJ μ₁ μf hvol hμ
    W hWP hW hWirr w₀ hw₀ (κ k) z

/-- Finite vectors for a compact subgroup come from the finite vectors on the real
factor tensored with the level multiplicity space. -/
def quotientLevelSummandFiniteTensorEquiv :
    (FiniteVectors.subrepresentation ρW).toSubmodule ⊗[ℂ] M ≃ₗ[ℂ]
      (FiniteVectors.subrepresentation ρP).toSubmodule :=
  (FiniteVectors.tensorTrivialEquiv ρW M).toLinearEquiv.trans
    (FiniteVectors.linearEquivOfIntertwines e
      (quotientLevelSummandTensorEquiv_comp σ μH ν hν S P J hJ μ₁ μf hvol hμ
        W hWP hW hWirr w₀ hw₀ κ))

include hJ hvol hμ hWP in
theorem quotientLevelSummandFiniteTensorEquiv_coe
    (z : (FiniteVectors.subrepresentation ρW).toSubmodule ⊗[ℂ] M) :
    (quotientLevelSummandFiniteTensorEquiv σ μH ν hν S P J hJ μ₁ μf hvol hμ
      W hWP hW hWirr w₀ hw₀ κ z : Pj) =
      e ((FiniteVectors.subrepresentation ρW).toSubmodule.subtype.rTensor M z) :=
  rfl

end FiniteVectors

end Langlands.Shimura.KottwitzGlobal
