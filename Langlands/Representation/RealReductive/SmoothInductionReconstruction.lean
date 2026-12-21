import Langlands.Representation.RealReductive.HilbertSmoothAction
import Langlands.Representation.RealReductive.SmoothInductionTopology
import Langlands.Representation.RealReductive.InductionCompactContinuous
import Langlands.Representation.RealReductive.InductionContinuousTranslation
import Langlands.Representation.Archimedean.CoverCompactL2DerivativeRepresentatives

/-! # Reconstruction of normalized sections from smooth vectors of Hilbert induction -/

set_option autoImplicit false
noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.Archimedean Function _root_.Topology
open scoped _root_.Topology

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup) (ν : P.ComplexDual)

local notation "S" => P.normalizedInductionSmooth σ ν
local notation "p₀" => MonoidHom.id G
local notation "hp₀" => isFiniteCentralCover_id G
local notation "K" => R.maximalCompact
local notation "γ" => R.coverOneParameter p₀

local instance : CompactSpace ↥(R.coverMaximalCompact p₀) := inferInstanceAs (CompactSpace ↥K)

open MeasureTheory HilbertSmooth Multiplicative

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

local notation "μ" => R.maximalCompactHaar
local notation "LpK" => Lp σ.Space 2 μ
local notation "π" => P.normalizedInduction σ ν
local notation "V" => P.normalizedInductionSpace σ ν
local notation "H" => HilbertSmooth R π
local notation "𝔨" => R.realKAlgebra
local notation "J" => ContinuousMap.toLp (E := σ.Space) 2 μ ℂ

set_option maxHeartbeats 650000

local instance : T2Space ↥(R.coverMaximalCompact p₀) := by
  let : T2Space G := t2Space_group R
  infer_instance
local instance : SecondCountableTopology ↥(R.coverMaximalCompact p₀) :=
  inferInstanceAs (SecondCountableTopology ↥K)
local instance : MeasurableSpace ↥(R.coverMaximalCompact p₀) := R.maximalCompactMeasurableSpace
local instance : BorelSpace ↥(R.coverMaximalCompact p₀) := R.maximalCompactBorelSpace

private abbrev coverHaarId : Measure ↥(R.coverMaximalCompact p₀) := μ
local instance : (coverHaarId (R := R)).IsHaarMeasure := R.isHaarMeasure_maximalCompactHaar
local instance : IsProbabilityMeasure (coverHaarId (R := R)) := R.isProbabilityMeasure_maximalCompactHaar

private theorem compactLeftRegular_induction (k : K) (x : V) :
    compactLeftRegular μ k (x : LpK) = (P.normalizedInductionRep σ ν k x : LpK) := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving (x : LpK) (measurePreserving_mul_left μ k⁻¹)).trans
    (P.ae_normalizedInductionRep_compact σ ν k x).symm

/-- Compact left derivatives as a family of Hilbert coordinates. -/
def compactHilbertWords : H →L[ℂ] (List 𝔨 → LpK) :=
  ContinuousLinearMap.pi fun w => (V).subtypeL.comp
    (derivative R π (w.map fun X : 𝔨 => -(X : R.lieAlgebra)))

private theorem isDerivativeFamily_compactHilbertWords (x : H) :
    R.IsCoverCompactL2LeftDerivativeFamily p₀ (coverHaarId (R := R)) (P.compactHilbertWords σ ν x) := by
  intro X w
  let Y : R.lieAlgebra := -(X : R.lieAlgebra)
  let u := w.map fun Z : 𝔨 => -(Z : R.lieAlgebra)
  have hd := hasDerivAt_action_exp_smul π
    (hasLieDerivativeFrechet_of_mem (toSmooth R π (word R π u x)).property Y) 0
  rw [zero_smul, R.exp_zero, map_one] at hd
  have hd' : HasDerivAt (fun t : ℝ => P.normalizedInductionRep σ ν (R.exp (t • Y))
      (derivative R π u x)) (derivative R π (Y :: u) x : V) 0 := hd
  apply (((V).subtypeL.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd').congr_of_eventuallyEq
  refine Filter.Eventually.of_forall fun t => ?_
  let k : K := R.compactOneParameter p₀ X (ofAdd t)
  have hk : (k : G)⁻¹ = R.exp (t • Y) := by
    change (R.compactOneParameter p₀ X (ofAdd t) : G)⁻¹ = _
    rw [R.coe_compactOneParameter p₀ hp₀]
    simp only [RealReductiveGroup.coverOneParameter, oneParameterLift_id_apply,
      Y, smul_neg, R.exp_neg]
  change compactLeftRegular μ k⁻¹ ((V).subtypeL (derivative R π u x)) =
    (P.normalizedInductionRep σ ν (R.exp (t • Y)) (derivative R π u x) : LpK)
  rw [← hk]
  exact P.compactLeftRegular_induction σ ν k⁻¹ (derivative R π u x)

/-- The continuous representative on the maximal compact subgroup. -/
def smoothHilbertRestriction : H →L[ℂ] C(K, σ.Space) :=
  (R.coverCompactL2DerivativeRepresentative p₀ (coverHaarId (R := R)) («V» := σ.Space) hp₀ []).comp
    (P.compactHilbertWords σ ν)

theorem toLp_smoothHilbertRestriction (x : H) :
    J (P.smoothHilbertRestriction σ ν x) = (V).subtypeL (derivative R π [] x) :=
  R.toLp_coverCompactL2DerivativeRepresentative p₀ (coverHaarId (R := R)) hp₀ _
    (P.isDerivativeFamily_compactHilbertWords σ ν x) []

/-- Evaluation at the identity on the smooth vectors of Hilbert induction. -/
def smoothHilbertEvaluation : H →L[ℂ] σ.Space :=
  (ContinuousMap.evalCLM ℂ (1 : K)).comp (P.smoothHilbertRestriction σ ν)

private theorem covariant_smoothHilbertRestriction (x : H) :
    P.IsCompactCovariant σ (P.smoothHilbertRestriction σ ν x) :=
  P.isCompactCovariant_of_toLp_eq σ ν (derivative R π [] x) _
    (P.toLp_smoothHilbertRestriction σ ν x)

theorem smoothHilbertEvaluation_action (x : H) (g : G) :
    P.smoothHilbertEvaluation σ ν (action R π g⁻¹ x) =
      P.compactExtension σ ν (P.smoothHilbertRestriction σ ν x) g := by
  let F : C(G, σ.Space) := ⟨P.compactExtension σ ν (P.smoothHilbertRestriction σ ν x),
    continuous_compactExtension (P.covariant_smoothHilbertRestriction σ ν x)
      (P.smoothHilbertRestriction σ ν x).continuous⟩
  have he : P.continuousCompactTranslate σ F 1 = P.smoothHilbertRestriction σ ν x := by
    ext k
    change F ((1 : G)⁻¹ * k) = _
    rw [inv_one, one_mul]
    exact compactExtension_apply_compact (P.covariant_smoothHilbertRestriction σ ν x) k
  have ht : P.smoothHilbertRestriction σ ν (action R π g⁻¹ x) =
      P.continuousCompactTranslate σ F g⁻¹ := by
    apply ContinuousMap.toLp_injective (p := 2) (𝕜 := ℂ) μ
    rw [P.toLp_smoothHilbertRestriction]
    exact (P.toLp_continuousCompactTranslate σ ν F
      (compactExtension_mul (P.covariant_smoothHilbertRestriction σ ν x))
      (derivative R π [] x) (he ▸ P.toLp_smoothHilbertRestriction σ ν x) g⁻¹).symm
  change P.smoothHilbertRestriction σ ν (action R π g⁻¹ x) 1 = F g
  rw [ht]
  change F (g⁻¹⁻¹ * 1) = F g
  rw [inv_inv, mul_one]

/-- Reconstruct a smooth covariant section from every smooth vector of Hilbert induction. -/
def smoothInductionReconstruct : H →ₗ[ℂ] S :=
  (LinearMap.pi fun g : G => (P.smoothHilbertEvaluation σ ν).toLinearMap.comp
    (action R π g⁻¹)).codRestrict _ fun x => by
      apply P.mem_normalizedInductionSmooth_of_covariant σ ν
      · exact isSmoothAlong_inverse_action R π (P.smoothHilbertEvaluation σ ν) x
      · intro g s
        change P.smoothHilbertEvaluation σ ν (action R π (g * s)⁻¹ x) =
          P.inducingRep σ ν s⁻¹ (P.smoothHilbertEvaluation σ ν (action R π g⁻¹ x))
        rw [P.smoothHilbertEvaluation_action, P.smoothHilbertEvaluation_action]
        exact compactExtension_mul (P.covariant_smoothHilbertRestriction σ ν x) g s

theorem smoothInductionReconstruct_apply (x : H) (g : G) :
    (P.smoothInductionReconstruct σ ν x).val g =
      P.smoothHilbertEvaluation σ ν (action R π g⁻¹ x) := rfl

theorem embed_smoothInductionReconstruct (x : H) :
    P.normalizedInductionEmbed σ ν (P.smoothInductionReconstruct σ ν x) = derivative R π [] x := by
  have he : P.normalizedInductionCompactRestriction σ ν (P.smoothInductionReconstruct σ ν x) =
      P.smoothHilbertRestriction σ ν x := by
    ext k
    change (P.smoothInductionReconstruct σ ν x).val k = _
    rw [P.smoothInductionReconstruct_apply, P.smoothHilbertEvaluation_action]
    exact compactExtension_apply_compact (P.covariant_smoothHilbertRestriction σ ν x) k
  apply Subtype.ext
  change J (P.normalizedInductionCompactRestriction σ ν (P.smoothInductionReconstruct σ ν x)) =
    (V).subtypeL (derivative R π [] x)
  rw [he, P.toLp_smoothHilbertRestriction]

theorem continuous_smoothInductionReconstruct (hσ : σ.IsUnitary) :
    Continuous[inferInstance, P.smoothInductionTopology σ ν] (P.smoothInductionReconstruct σ ν) := by
  rw [P.continuous_smoothInduction_iff_joint σ ν hσ]
  intro w
  let L := P.smoothHilbertEvaluation σ ν
  refine ((L.comp (inverseWord R π w)).continuous.comp ((HilbertSmooth.continuous_action R π).comp
    (continuous_snd.inv.prodMk continuous_fst))).congr fun z => ?_
  exact (iteratedRightDerivative_inverse_action R π L w z.2 z.1).symm

end Langlands.RealReductive.ParabolicPair
