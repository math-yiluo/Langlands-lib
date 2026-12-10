import Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

/-!
# Leading coefficients on rays of a parabolic chamber

The scalar opposite integral identifies the normalized ray limit with an
inducing matrix coefficient. Compact translates make the two evaluations in
that coefficient nonzero.
-/

noncomputable section

set_option autoImplicit false

open Filter Langlands.Archimedean Topology
open scoped InnerProductSpace

namespace Langlands.RealReductive

open private eq_zero_of_compact_values_eq_zero normalizedInductionEmbed_injective
  isOrbitFinite_eval_one from
  Langlands.Representation.RealReductive.LanglandsClassification.LanglandsQuotientUniqueFromInputs

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- The two evaluations in the normalized ray limit are given by the
opposite integral and by ordinary evaluation. The former is nonzero
on some vector and the latter detects nonzero vectors after compact translation. -/
def InducedLeadingCoefficientsStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  TemperedOppositeIntertwiningStatement.{u, v, w} R →
  TemperedOppositeCoefficientLimitStatement.{u, v, w} R →
  R.IsInnerType →
  ∀ (P : ParabolicPair R) (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual),
    IsLanglandsData P σ ν →
    let π := P.normalizedInduction σ ν
    let X := harishChandraSpace R π.toFrechet
    ∃ b z : X → σ.Space,
      (∃ x : X, b x ≠ 0) ∧
      (∀ y : X, y.val ≠ 0 → ∃ k : R.maximalCompact,
        z (harishChandraKAction R π.toFrechet k y) ≠ 0) ∧
      ∀ (x y : X) (m : P.zeroLeviSubgroup) (H : P.splitPart),
        (∀ α ∈ P.positiveRoots, 0 < α H) →
        Tendsto
          (fun t : ℝ => Complex.exp ((P.rho (t • H) : ℂ) - ν (t • H)) *
            @inner ℂ π.Space _ y.val (π.action ((P.splitPartExp (t • H) : G) * (m : G)) x.val))
          atTop (𝓝 ⟪z y, σ.action m (b x)⟫_ℂ)

private theorem eval_compact_translate (P : ParabolicPair R)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (F F' : P.normalizedInductionSmooth σ ν) (k : R.maximalCompact)
    (h : P.normalizedInductionEmbed σ ν F' =
      (P.normalizedInduction σ ν).action (k : G) (P.normalizedInductionEmbed σ ν F)) :
    F'.val 1 = F.val ((k : G)⁻¹) := by
  have hEq : F' = P.normalizedInductionTranslation σ ν (k : G) F :=
    normalizedInductionEmbed_injective P σ ν (h.trans
      (P.normalizedInduction_action_embed σ ν (k : G) F))
  rw [hEq, P.normalizedInductionTranslation_apply, mul_one]

theorem inducedLeadingCoefficients : InducedLeadingCoefficientsStatement.{u, v, w} R := by
  classical
  intro hIntertwining hLimit hR P σ ν hData
  let π := P.normalizedInduction σ ν
  let V := π.toFrechet
  let V' := (P.opposite.normalizedInduction σ ν).toFrechet
  let hHC := isHarishChandraModuleOf_harishChandra R V
  let hHC' := isHarishChandraModuleOf_harishChandra R V'
  let X := GKModule.ofRepresentation V (harishChandraKAction R V) (harishChandraLieAction R V) hHC
  let X' := GKModule.ofRepresentation V' (harishChandraKAction R V') (harishChandraLieAction R V') hHC'
  obtain ⟨μ, hμ, _, hRay⟩ := hLimit hR P σ ν hData
  obtain ⟨j, hj, hjNe, hIntegral⟩ := hIntertwining hR P σ ν hData μ hμ
  change X.Space →ₗ[ℂ] X'.Space at j
  change X.IsIntertwiner X' j at hj
  choose F F' hF hF' hWeak using hIntegral
  refine ⟨fun x => (F' x).val 1, fun y => (F y).val 1, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ : ∃ x : X.Space, j x ≠ 0 := by
      by_contra! hz
      exact hjNe (LinearMap.ext hz)
    obtain ⟨k, hk⟩ : ∃ k : R.maximalCompact, (F' x).val k ≠ 0 := by
      by_contra! hz
      have hzero := eq_zero_of_compact_values_eq_zero P.opposite σ ν (F' x) hz
      apply hx
      apply Subtype.ext
      simpa only [hzero, map_zero] using! (hF' x).symm
    refine ⟨X.compactAction k⁻¹ x, ?_⟩
    have hAction : P.opposite.normalizedInductionEmbed σ ν (F' (X.compactAction k⁻¹ x)) =
        V'.action (k⁻¹ : R.maximalCompact) (P.opposite.normalizedInductionEmbed σ ν (F' x)) := by
      rw [hF', hj.1, hF']
      exact hHC'.1 k⁻¹ (j x)
    have hEval := eval_compact_translate P.opposite σ ν _ _ k⁻¹ hAction
    change (F' (X.compactAction k⁻¹ x)).val 1 ≠ 0
    rw [hEval, Subgroup.coe_inv, inv_inv]
    exact hk
  · intro y hy
    obtain ⟨k, hk⟩ : ∃ k : R.maximalCompact, (F y).val k ≠ 0 := by
      by_contra! hz
      have hzero := eq_zero_of_compact_values_eq_zero P σ ν (F y) hz
      exact hy (by simpa only [hzero, map_zero] using! (hF y).symm)
    refine ⟨k⁻¹, ?_⟩
    let y' : X.Space := X.compactAction k⁻¹ y
    have hAction : P.normalizedInductionEmbed σ ν (F y') =
        V.action (k⁻¹ : R.maximalCompact) (P.normalizedInductionEmbed σ ν (F y)) :=
      (hF y').trans ((hHC.1 k⁻¹ y).trans
        (congrArg (V.action (k⁻¹ : R.maximalCompact)) (hF y).symm))
    have hEval := eval_compact_translate P σ ν _ _ k⁻¹ hAction
    change (F y').val 1 ≠ 0
    rw [hEval, Subgroup.coe_inv, inv_inv]
    exact hk
  · intro x y m H hH
    have hx : P.normalizedInductionEmbed σ ν (F x) ∈ harishChandraSpace R V :=
      (hF x).symm ▸ x.property
    have hy : P.normalizedInductionEmbed σ ν (F y) ∈ harishChandraSpace R V :=
      (hF y).symm ▸ y.property
    have hCov : (F' x).val ((m : G)⁻¹) = σ.action m ((F' x).val 1) := by
      have h := ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth (F' x).property 1
        (m⁻¹ : P.zeroLeviSubgroup) (m⁻¹).property
      change (F' x).val (1 * (m : G)⁻¹) = σ.action (m⁻¹)⁻¹ ((F' x).val 1) at h
      simpa only [one_mul, inv_inv] using h
    have hPairing := (hWeak x ((m : G)⁻¹) ((F y).val 1)
      (isOrbitFinite_eval_one P σ ν (F y) hy)).2
    have hTend := (hRay (F x) (F y) hx hy m H hH).2
    simpa only [hF x, hF y, ← hPairing, hCov] using! hTend

end Langlands.RealReductive
