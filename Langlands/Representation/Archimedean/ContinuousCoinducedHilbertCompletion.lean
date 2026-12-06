import Langlands.Representation.Archimedean.ContinuousCoinducedInvariantForm
import Langlands.Representation.Archimedean.ContinuousCoinducedExponentialTwist
import Langlands.Representation.Unitary.Completion
import Langlands.Representation.Unitary.TemperedComponentGNS

/-! # The Hilbert completion of continuous coinduction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open ContRepresentation MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration
open scoped NNReal ENNReal InnerProductSpace Topology

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {P : Subgroup G} [LocallyCompactSpace P] [MeasurableSpace P] [BorelSpace P]
  (π : ContRepresentation ℂ P V)
  (b : C(G, ℝ≥0)) (hb : HasCompactSupport b)
  (μG : Measure G) [μG.IsHaarMeasure] [μG.IsMulRightInvariant]
  (μP : Measure P) [μP.IsHaarMeasure]
  (hnorm : IsNormalizingFunction P μP.inv fun x => (b x : ℝ≥0∞))
  (hmod : ∀ (p : P) (v : V), ‖π p v‖ ^ 2 = (modularCharacter p : ℝ) * ‖v‖ ^ 2)

local notation "Sections" => π.coindV (subgroupSubtypeHom P)
local notation "A" => π.coind (subgroupSubtypeHom P)
local notation "B" => coinducedInvariantPositiveForm π b hb μG μP hnorm hmod
local notation "H" => InvariantPositiveForm.HilbertCompletion B

/-- The continuous section space embeds densely in the Hilbert completion for
the invariant weighted inner product. -/
def coinducedHilbertEmbedding : Sections →L[ℂ] H := by
  refine ⟨(B).toHilbert, continuous_of_continuousAt_zero (B).toHilbert ?_⟩
  have hnorm_eq (f : Sections) : ‖(B).toHilbert f‖ = ‖coinducedWeightedL2 π b hb μG f‖ := by
    rw [InvariantPositiveForm.norm_toHilbert]
    change Real.sqrt (RCLike.re ⟪coinducedWeightedL2 π b hb μG f,
      coinducedWeightedL2 π b hb μG f⟫_ℂ) = _
    rw [← norm_sq_eq_re_inner, Real.sqrt_sq (norm_nonneg _)]
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [hnorm_eq]
  simpa only [map_zero, norm_zero] using
    (continuous_coinducedWeightedL2 π b hb μG).norm.tendsto (0 : Sections)

local notation "J" => coinducedHilbertEmbedding π b hb μG μP hnorm hmod

theorem coinducedHilbertEmbedding_injective : Function.Injective J :=
  (B).toHilbert_injective

theorem coinducedHilbertEmbedding_denseRange : DenseRange J :=
  (B).denseRange_toHilbert

/-- The bounded operators extending right translation to the Hilbert completion. -/
def coinducedHilbertAction : G →* (H →L[ℂ] H) where
  toFun := (B).completedLinearMap
  map_one' := ContinuousLinearMap.ext (B).completedLinearMap_one
  map_mul' g h := ContinuousLinearMap.ext ((B).completedLinearMap_mul g h)

local notation "β" => coinducedHilbertAction π b hb μG μP hnorm hmod

@[simp]
theorem coinducedHilbertAction_embedding (g : G) (f : Sections) :
    β g (J f) = J (A g f) :=
  (B).completedLinearMap_toHilbert g f

theorem inner_coinducedHilbertAction (g : G) (x y : H) :
    ⟪β g x, β g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  (B).completedOperator_inner g x y

theorem isContinuousRepresentation_coinducedHilbertAction :
    IsContinuousRepresentation β := by
  refine Langlands.Analysis.TemperedComponent.isContinuousRepresentation_of_dense β
    (fun g => ?_) (Set.range J) ((coinducedHilbertEmbedding_denseRange π b hb μG μP hnorm hmod).mono
      Submodule.subset_span) ?_
  · apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖(B).completedOperator g x‖ ≤ 1 * ‖x‖
    rw [InvariantPositiveForm.completedOperator_norm, one_mul]
  · rintro _ ⟨f, rfl⟩
    simp only [coinducedHilbertAction_embedding]
    apply (J).continuous.comp
    apply continuous_induced_rng.2
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun x : G × G => f.val (x.2 * x.1))
    exact f.val.continuous.comp (continuous_snd.mul continuous_fst)

section CompactPicture

variable {K : Subgroup G} {τ : ContRepresentation ℂ (P ⊓ K : Subgroup G) V}
  (hτ : ∀ p : (P ⊓ K : Subgroup G), τ p = π (Subgroup.inclusion inf_le_left p))
  (hPK : Function.Surjective fun a : P × K => (a.1 : G) * (a.2 : G))
  (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
  (hπ : Continuous fun x : P × V => π x.1 x.2)

local notation "R" => ContRepresentation.Equiv.toContinuousLinearEquiv
  (coindRestrictCompactEquiv hτ hPK hP hK hπ)

/-- The canonical embedding in the Hilbert completion expressed in the
compact section model. -/
def compactCoinducedHilbertEmbedding : τ.coindV (subgroupInclusionHom inf_le_right) →L[ℂ] H :=
  (J).comp (R).symm.toContinuousLinearMap

local notation "Jc" => compactCoinducedHilbertEmbedding π b hb μG μP hnorm hmod hτ hPK hP hK hπ

theorem compactCoinducedHilbertEmbedding_injective : Function.Injective Jc :=
  (coinducedHilbertEmbedding_injective π b hb μG μP hnorm hmod).comp (R).symm.injective

theorem compactCoinducedHilbertEmbedding_denseRange : DenseRange Jc :=
  (coinducedHilbertEmbedding_denseRange π b hb μG μP hnorm hmod).comp
    (R).symm.surjective.denseRange (J).continuous

theorem coinducedHilbertAction_compactEmbedding
    (g : G) (f : τ.coindV (subgroupInclusionHom inf_le_right)) :
    β g (Jc f) = Jc ((R) (A g ((R).symm f))) := by
  change β g (J ((R).symm f)) = J ((R).symm ((R) (A g ((R).symm f))))
  rw [ContinuousLinearEquiv.symm_apply_apply, coinducedHilbertAction_embedding]

end CompactPicture

section ExponentialTwist

variable {d : ℕ} (logP : P →ₜ* Multiplicative (Fin d → ℝ))

private theorem norm_coinductionTwistFactor_imaginary
    (t x : Fin d → ℝ) :
    ‖coinductionTwistFactor (fun i => (t i : ℂ) * Complex.I) x‖ = 1 := by
  rw [coinductionTwistFactor, Complex.norm_exp]
  simp [Complex.re_sum, Complex.mul_re, Complex.mul_im]

omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G]
    [BorelSpace G] [MeasurableSpace P] [BorelSpace P] in
include hmod in
/-- Imaginary exponential parameters preserve the modular scaling of the inducing norm. -/
theorem norm_sq_coinductionExponentialTwist_imaginary
    (t : Fin d → ℝ) (p : P) (x : V) :
    ‖coinductionExponentialTwist π logP (fun i => (t i : ℂ) * Complex.I) p x‖ ^ 2 =
      (modularCharacter p : ℝ) * ‖x‖ ^ 2 := by
  rw [coinductionExponentialTwist_apply, norm_smul, norm_coinductionTwistFactor_imaginary,
    one_mul, hmod]

end ExponentialTwist

end Langlands.Archimedean
