import Langlands.Shimura.PEL.HarrisKottwitzNormOnePacket
import Langlands.Shimura.PEL.HarrisKottwitzNormOneRealRepresentation
import Langlands.Shimura.PEL.HarrisKottwitzNormOnePacketConstruction
import Langlands.Shimura.PEL.HarrisKottwitzNormOneExponential

/-! # Extension of Hilbert actions of the signed norm-one Harris group

See the paired Markdown.
-/

noncomputable section

open NumberField Algebra Langlands.Archimedean MeasureTheory
open scoped Classical TensorProduct InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "I" => E →+* ℝ
local notation "σ" => D.rationalInvolution
local notation "σR" => (σ).baseChange ℝ
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K" => D.archimedeanCentralizer C
local notation "L₁" => HarrisUnitaryLieAlgebra n I
local notation "P₁" => harrisUnitaryStabilizerPair n I C.distinguished
local notation "sK" => harrisNormOneCompactAction D C
local notation "𝔲₀" => ((σR).lieMultiplierHom D.injective_algebraMap_real).ker
local notation "νL" => (σR).lieMultiplier D.injective_algebraMap_real
local notation "pU" => (σR).unitaryLieProjection D.injective_algebraMap_real
local notation "pL" => harrisUnitaryLieProjection n I
local notation "φ" => D.complexLieChartEquiv C
local notation "inc" => normOneLieInclusion D C

section Derivative

variable {V : Type h} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- Differentiation along the norm-one exponential curves and of the positive scalar
character gives differentiation of the extended action along every real exponential
curve. -/
theorem hasDerivAt_extendNormOneAction_pointsExp
    (χ : Subgroup.center G →* ℂˣ) (π : G₁ →* (V →L[ℂ] V)) (S : Submodule ℂ V)
    (s : ℂ) (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ S)
    (hχ : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (hξ : ∀ (X : 𝔲₀) (x : S),
      HasDerivAt (fun t : ℝ => π (normOnePointsExp D C (t • X)) (x : V))
        (ξ (harrisNormOneLieDirection D C X) x : V) 0)
    (X : D.realLieAlgebra) (x : S) :
    HasDerivAt (fun t : ℝ => extendNormOneAction σ χ π (D.pointsExp C (t • X)) (x : V))
      (extendNormOneLieAction D C s ξ ((1 : ℂ) ⊗ₜ[ℝ] X) x : V) 0 := by
  have h := harrisNormOneExponentialDerivative D C χ π s X (x : V)
    (ξ (harrisNormOneLieDirection D C (pU X)) x : V) hχ (hξ (pU X) x)
  have hFactor : (φ ((1 : ℂ) ⊗ₜ[ℝ] X)).factor = (νL X : ℂ) := by
    rw [D.complexLieChartEquiv_tmul C, one_smul]
    rfl
  change HasDerivAt _
    ((ξ (pL (φ ((1 : ℂ) ⊗ₜ[ℝ] X))) x +
      ((φ ((1 : ℂ) ⊗ₜ[ℝ] X)).factor / 2 * s) • x : S) : V) 0
  rw [harrisUnitaryLieProjection_complexChart_tmul, hFactor]
  simpa only [Submodule.coe_add, Submodule.coe_smul, Complex.ofReal_div,
    Complex.ofReal_ofNat] using h

end Derivative

section Extension

variable {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- The real representation obtained from a Hilbert action of the signed norm-one group
`|ν| = 1`, with its differentiated action on the finite vectors of the signature unitary
compact subgroup, by a continuous central character and the derivative of its restriction
to the positive scalars. The action of `G` is `extendNormOneAction`. -/
def signedNormOneExtension (π : G₁ →* (V →L[ℂ] V)) (hπ : IsContinuousRepresentation π)
    (hirr : IsTopologicallyIrreducible π) (hadm : IsAdmissibleGKModule (sK π))
    (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation (sK π)).toSubmodule)
    (hGK : (P₁).IsGKModule (FiniteVectors.representation (sK π)) ξ)
    (hdiff : ∀ (X : 𝔲₀) (x : (FiniteVectors.subrepresentation (sK π)).toSubmodule),
      HasDerivAt (fun t : ℝ => π (normOnePointsExp D C (t • X)) (x : V))
        (ξ (harrisNormOneLieDirection D C X) x : V) 0)
    (χ : Subgroup.center G →* ℂˣ) (s : ℂ) (hχ : Continuous χ)
    (hs : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0) :
    RealRepresentation.{u,v,w,h} D C :=
  letI : Module.Finite ℚ A := D.finite_rat
  have hn : 0 < n := Nat.zero_lt_of_lt D.rank_gt_one
  let e : (FiniteVectors.subrepresentation (harrisExtendedStabilizerAction D C χ π)).toSubmodule
      ≃ₗ[ℂ] (FiniteVectors.subrepresentation (sK π)).toSubmodule :=
    LinearEquiv.ofEq _ _ (finitePart_extendNormOneAction D C χ π hn)
  have hK (k : K) (x : (FiniteVectors.subrepresentation
      (harrisExtendedStabilizerAction D C χ π)).toSubmodule) :
      e (FiniteVectors.representation (harrisExtendedStabilizerAction D C χ π) k x) =
        extendNormOneCompactAction D C hn (positiveScalarCharacter σ χ)
          (FiniteVectors.representation (sK π)) k (e x) :=
    Subtype.ext (congrArg (fun a : Representation ℂ K V => a k (x : V))
      (extendNormOneAction_compactAction D C χ π hn))
  { Space := V
    action := extendNormOneAction σ χ π
    continuous_action := isContinuousRepresentation_extendNormOneAction σ hχ hπ
    irreducible := (isTopologicallyIrreducible_extendNormOneAction_iff σ χ π).mpr hirr
    admissible := isAdmissible_extendNormOneAction D C χ π hadm
    lie := e.symm.lieConj.toLieHom.comp (extendNormOneLieAction D C s ξ)
    isGKModule := isGKModule_of_equiv e hK
      (harrisNormOneGKExtension D C hn (positiveScalarCharacter σ χ) s
        (FiniteVectors.representation (sK π)) ξ
        (continuous_positiveScalarCharacter σ hχ) hs hGK)
    differentiates := fun X x =>
      hasDerivAt_extendNormOneAction_pointsExp D C χ π _ s ξ hs hdiff X (e x) }

/-- The extension restricts to the given action on the signed norm-one group. -/
theorem signedNormOneExtension_action (π : G₁ →* (V →L[ℂ] V)) (hπ : IsContinuousRepresentation π)
    (hirr : IsTopologicallyIrreducible π) (hadm : IsAdmissibleGKModule (sK π))
    (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation (sK π)).toSubmodule)
    (hGK : (P₁).IsGKModule (FiniteVectors.representation (sK π)) ξ)
    (hdiff : ∀ (X : 𝔲₀) (x : (FiniteVectors.subrepresentation (sK π)).toSubmodule),
      HasDerivAt (fun t : ℝ => π (normOnePointsExp D C (t • X)) (x : V))
        (ξ (harrisNormOneLieDirection D C X) x : V) 0)
    (χ : Subgroup.center G →* ℂˣ) (s : ℂ)
    (hχ : Continuous χ)
    (hs : HasDerivAt (fun t => (χ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ)) s 0)
    (g : G₁) :
    (signedNormOneExtension D C π hπ hirr hadm ξ hGK hdiff χ s hχ hs).action g.val = π g :=
  extendNormOneAction_apply_normOne σ χ π g

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The extension of a unitary action of the signed norm-one group with square-integrable
finite coefficients, the inverse coefficient character on the norm-one centre and the
dual infinitesimal character on the norm-one Lie algebra is a packet member. -/
theorem isPacketMember_signedNormOneExtension (π : G₁ →* (V →L[ℂ] V))
    (hπ : IsContinuousRepresentation π)
    (hirr : IsTopologicallyIrreducible π) (hadm : IsAdmissibleGKModule (sK π))
    (ξ : L₁ →ₗ⁅ℂ⁆ Module.End ℂ (FiniteVectors.subrepresentation (sK π)).toSubmodule)
    (hGK : (P₁).IsGKModule (FiniteVectors.representation (sK π)) ξ)
    (hdiff : ∀ (X : 𝔲₀) (x : (FiniteVectors.subrepresentation (sK π)).toSubmodule),
      HasDerivAt (fun t : ℝ => π (normOnePointsExp D C (t • X)) (x : V))
        (ξ (harrisNormOneLieDirection D C X) x : V) 0)
    (μ : Measure G₁)
    (χ : Subgroup.center G →* ℂˣ)
    (hρ : IsIrreducibleCoefficient D ρ)
    (hχρ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hc : Continuous χ⁻¹) (s : ℂ)
    (hs : HasDerivAt (fun t => (χ⁻¹ (scalarCentral σ (positiveRealScalarExp t).val) : ℂ))
      s 0)
    (hunit : ∀ (g : G₁) (x y : V), ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hLp : ∀ x y : (FiniteVectors.subrepresentation (sK π)).toSubmodule,
      MemLp (fun g : G₁ => ⟪(x : V), π g (y : V)⟫_ℂ) 2 μ)
    (hcen : ∀ (z : Subgroup.center G) (hz : z.val ∈ normOne σ) (x : V),
      π ⟨z.val, hz⟩ x = (χ⁻¹ z : ℂ) • x)
    (hinf : HasCommonInfinitesimalCharacter ((coefficientDualLie D ρ).comp inc) ξ) :
    IsPacketMember D C ρ μ χ
      (signedNormOneExtension D C π hπ hirr hadm ξ hGK hdiff χ⁻¹ s hc hs) := by
  let P := signedNormOneExtension D C π hπ hirr hadm ξ hGK hdiff χ⁻¹ s hc hs
  let S : Submodule ℂ V := P.finitePart.toSubmodule
  let T : Submodule ℂ V := (FiniteVectors.subrepresentation (sK π)).toSubmodule
  have hS : S = T :=
    finitePart_extendNormOneAction D C χ⁻¹ π (Nat.zero_lt_of_lt D.rank_gt_one)
  let e : S ≃ₗ[ℂ] T := LinearEquiv.ofEq S T hS
  have hZ : HasCentralCharacter σ P.linearAction χ⁻¹ :=
    (hasCentralCharacter_extendNormOneAction_iff σ χ⁻¹ π).mpr hcen
  have hact (g : G₁) : P.action g.val = π g :=
    extendNormOneAction_apply_normOne σ χ⁻¹ π g
  refine ⟨⟨?_, ?_⟩, hZ, ?_⟩
  · intro g x y
    change ⟪P.action g.val x, P.action g.val y⟫_ℂ = ⟪x, y⟫_ℂ
    rw [hact]
    exact hunit g x y
  · change ∀ x y : S, MemLp (fun g : G₁ => ⟪x.val, P.action g.val y.val⟫_ℂ) 2 μ
    simp_rw [hact]
    rw [hS]
    exact hLp
  · apply (hasDualInfinitesimalCharacter_iff_normOne_of_centralCharacter D C ρ χ P hρ hχρ
      hZ).mpr
    have hLie : P.lie.comp inc = e.symm.lieConj.toLieHom.comp ξ := by
      apply LieHom.ext
      intro Y
      change e.symm.lieConj (extendNormOneLieAction D C s ξ (inc Y)) = e.symm.lieConj (ξ Y)
      rw [extendNormOneLieAction_inclusion]
    rw [hLie, commonCharacter_conj_iff]
    exact hinf

end Extension

end Langlands.Shimura.KottwitzReal
