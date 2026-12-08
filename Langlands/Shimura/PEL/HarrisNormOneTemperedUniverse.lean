import Langlands.Shimura.PEL.HarrisTemperedOrbitalHaarScaling
import Langlands.Representation.Archimedean.SmoothHilbertTransport
import Langlands.Analysis.OperatorTraceIsometry
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Hilbert-space universe transport for Harris tempered traces -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.TraceFormula
open scoped InnerProductSpace TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

namespace Langlands.Shimura.KottwitzReal

universe u v w j h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "𝔤" => D.complexLieAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace RealRepresentation

variable {D C} (P : RealRepresentation.{u,v,w,j} D C)
  {H : Type h} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (e : P.Space ≃ₗᵢ[ℂ] H)

private abbrev transportedAction : G →* (H →L[ℂ] H) :=
  Langlands.Archimedean.transportRepresentation e.toContinuousLinearEquiv P.action

private theorem transportedAction_image (g : G) (x : P.Space) :
    transportedAction P e g (e x) = e (P.action g x) :=
  transportRepresentation_apply_image e.toContinuousLinearEquiv P.action g x

private abbrev transportedCompact : Representation ℂ K∞ H :=
  (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp (transportedAction P e)).comp
    (Subgroup.subtype K∞)

local notation "V'" => (FiniteVectors.subrepresentation (transportedCompact P e)).toSubmodule
local notation "ρ'" => FiniteVectors.representation (transportedCompact P e)

private def compactTransport :
    Representation.IntertwiningMap (P.linearAction.comp (Subgroup.subtype K∞))
      (transportedCompact P e) where
  toLinearMap := e.toLinearEquiv.toLinearMap
  isIntertwining' k := LinearMap.ext
    (fun x => (transportRepresentation_apply_image e.toContinuousLinearEquiv P.action k.val x).symm)

private def compactTransportInverse :
    Representation.IntertwiningMap (transportedCompact P e)
      (P.linearAction.comp (Subgroup.subtype K∞)) where
  toLinearMap := e.symm.toLinearEquiv.toLinearMap
  isIntertwining' k := by
    apply LinearMap.ext
    intro y
    change e.symm (e (P.action k.val (e.symm y))) = P.action k.val (e.symm y)
    rw [e.symm_apply_apply]

private def transportFiniteEquiv : P.finitePart.toSubmodule ≃ₗ[ℂ] V' :=
  { (FiniteVectors.map (compactTransport P e)).toLinearMap with
    invFun := FiniteVectors.map (compactTransportInverse P e)
    left_inv := fun x => Subtype.ext (e.symm_apply_apply x.val)
    right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val) }

private theorem transportFiniteEquiv_compactAction (k : K∞) (x : P.finitePart.toSubmodule) :
    transportFiniteEquiv P e (P.compactAction k x) = ρ' k (transportFiniteEquiv P e x) := by
  apply Subtype.ext
  exact (transportRepresentation_apply_image e.toContinuousLinearEquiv P.action k.val x.val).symm

private def transportedLie : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V' :=
  ((transportFiniteEquiv P e).conjAlgEquiv ℂ).toAlgHom.toLieHom.comp P.lie

private theorem transportFiniteEquiv_lie (X : 𝔤) (x : P.finitePart.toSubmodule) :
    transportFiniteEquiv P e (P.lie X x) = transportedLie P e X (transportFiniteEquiv P e x) := by
  let b := transportFiniteEquiv P e
  change b (P.lie X x) = b (P.lie X (b.symm (b x)))
  rw [b.symm_apply_apply]

private theorem transportedGK : (D.archimedeanPair C).IsGKModule ρ' (transportedLie P e) := by
  let b := transportFiniteEquiv P e
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y
    exact (FiniteVectors.isFiniteVector_map_iff (FiniteVectors.inclusion _)
      (FiniteVectors.inclusion_injective _) y).mp y.prop
  · intro y ℓ
    obtain ⟨x, rfl⟩ := b.surjective y
    have h := P.isGKModule.2.1 x (ℓ.comp b.toLinearMap)
    change Continuous (fun k : K∞ => ℓ (b (P.compactAction k x))) at h
    simpa only [b, transportFiniteEquiv_compactAction] using h
  · intro γ X hγ y ℓ
    obtain ⟨x, rfl⟩ := b.surjective y
    have h := P.isGKModule.2.2.1 γ X hγ x (ℓ.comp b.toLinearMap)
    change HasDerivAt (fun t => ℓ (b (P.compactAction (γ t) x))) (ℓ (b (P.lie X x))) 0 at h
    simpa only [b, transportFiniteEquiv_compactAction, transportFiniteEquiv_lie] using h
  · intro k X y
    obtain ⟨x, rfl⟩ := b.surjective y
    simpa only [b, transportFiniteEquiv_compactAction, transportFiniteEquiv_lie] using
      congrArg b (P.isGKModule.2.2.2 k X x)

private theorem transportedDifferentiates (X : D.realLieAlgebra) (y : V') :
    HasDerivAt (fun t : ℝ => transportedAction P e (D.pointsExp C (t • X)) (y : H))
      (transportedLie P e ((1 : ℂ) ⊗ₜ[ℝ] X) y : H) 0 := by
  obtain ⟨x, rfl⟩ := (transportFiniteEquiv P e).surjective y
  have hd := (e.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) (P.differentiates X x)
  change HasDerivAt (fun t : ℝ => e (P.action (D.pointsExp C (t • X)) (x : P.Space)))
    ((transportFiniteEquiv P e (P.lie ((1 : ℂ) ⊗ₜ[ℝ] X) x) : V') : H) 0 at hd
  rw [transportFiniteEquiv_lie] at hd
  change HasDerivAt (fun t : ℝ => transportedAction P e (D.pointsExp C (t • X)) (e x.val)) _ 0
  simpa only [transportedAction_image] using hd

variable [CompleteSpace H]

/-- Transport a Harris Hilbert realization and its differentiated action through a
complex linear isometry equivalence, allowing different universes. -/
def transportIsometry : RealRepresentation.{u,v,w,h} D C where
  Space := H
  action := transportedAction P e
  continuous_action := P.continuous_action.transport e.toContinuousLinearEquiv P.action
  irreducible := P.irreducible.transport e.toContinuousLinearEquiv P.action
  admissible := P.admissible.transport e.toContinuousLinearEquiv P.action
  lie := transportedLie P e
  isGKModule := transportedGK P e
  differentiates := transportedDifferentiates P e

/-- The finite-vector matrix coefficients and the unitary action on the norm-one group
are preserved by isometric transport. -/
theorem isTempered_transportIsometry {μ : Measure G₁} (hP : P.IsTempered μ) :
    (P.transportIsometry e).IsTempered μ := by
  refine ⟨?_, ?_⟩
  · intro g y z
    obtain ⟨x, rfl⟩ := e.surjective y
    obtain ⟨w, rfl⟩ := e.surjective z
    change ⟪transportedAction P e g.val (e x), transportedAction P e g.val (e w)⟫_ℂ =
      ⟪e x, e w⟫_ℂ
    simpa only [transportedAction_image, e.inner_map_map] using hP.1 g x w
  · intro p hp y z
    change V' at y z
    obtain ⟨x, rfl⟩ := (transportFiniteEquiv P e).surjective y
    obtain ⟨w, rfl⟩ := (transportFiniteEquiv P e).surjective z
    change MemLp (fun g : G₁ => ⟪e x.val, transportedAction P e g.val (e w.val)⟫_ℂ)
      (ENNReal.ofReal p) μ
    simpa only [transportedAction_image, e.inner_map_map] using hP.2 p hp x w

/-- Transport preserves the central character on the full real group. -/
theorem hasCentralCharacter_transportIsometry {ξ : Subgroup.center G →* ℂˣ}
    (hξ : HasCentralCharacter σ P.linearAction ξ) :
    HasCentralCharacter σ (P.transportIsometry e).linearAction ξ := by
  intro z y
  obtain ⟨x, rfl⟩ := e.surjective y
  change transportedAction P e z.val (e x) = (ξ z : ℂ) • e x
  rw [transportedAction_image, show P.action z.val x = (ξ z : ℂ) • x from hξ z x, map_smul]

/-- The trace-class integrated action is conjugated by the Hilbert-space isometry. -/
theorem hasTrace_transportIsometry {μ : Measure G₁} {f : G → ℂ} {c : ℂ}
    (h : P.HasTrace μ f c) : (P.transportIsometry e).HasTrace μ f c := by
  obtain ⟨T, hT, htrace, hx⟩ := h
  refine ⟨isometryConj e T, isTraceClass_isometryConj e T hT,
    (operatorTrace_isometryConj e T hT).trans htrace, ?_⟩
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  let B := e.toContinuousLinearEquiv.toContinuousLinearMap
  have hfun (g : G₁) :
      B (f g.val • P.action g.val x) = f g.val • transportedAction P e g.val (e x) := by
    change e (f g.val • P.action g.val x) = _
    rw [map_smul, transportedAction_image]
  refine ⟨(B.integrable_comp (hx x).1).congr (Filter.Eventually.of_forall hfun), ?_⟩
  change isometryConj e T (e x) = ∫ g : G₁, f g.val • transportedAction P e g.val (e x) ∂μ
  rw [isometryConj_apply, (hx x).2]
  change B (∫ g : G₁, f g.val • P.action g.val x ∂μ) = _
  simpa only [hfun] using (B.integral_comp_comm (hx x).1).symm

end RealRepresentation

@[instance_reducible]
private def uliftInnerProductSpace (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    InnerProductSpace ℂ (ULift.{h} H) where
  toNormedSpace := ULift.normedSpace
  inner x y := inner ℂ x.down y.down
  norm_sq_eq_re_inner x := InnerProductSpace.norm_sq_eq_re_inner x.down
  conj_inner_symm x y := InnerProductSpace.conj_inner_symm x.down y.down
  add_left x y z := InnerProductSpace.add_left x.down y.down z.down
  smul_left x y c := InnerProductSpace.smul_left x.down y.down c

/-- Trace functions realized on small Hilbert spaces are also realized in any Hilbert-space
universe, with the same central character and Haar measure. -/
theorem normOneTemperedTraceFunctions_subset_ulift (χ : Subgroup.center G →* ℂˣ)
    (μ : Measure G₁) :
    normOneTemperedTraceFunctions.{u,v,w,0} D C χ μ ⊆
      normOneTemperedTraceFunctions.{u,v,w,h} D C χ μ := by
  rintro θ ⟨P, ξ, hP, hξ, hsplit, hθ⟩
  let H := ULift.{h} P.Space
  let _ : InnerProductSpace ℂ H := uliftInnerProductSpace P.Space
  let e : P.Space ≃ₗᵢ[ℂ] H := (LinearIsometryEquiv.ulift ℂ P.Space).symm
  exact ⟨P.transportIsometry e, ξ, P.isTempered_transportIsometry e hP,
    P.hasCentralCharacter_transportIsometry e hξ, hsplit,
    fun f => P.hasTrace_transportIsometry e (hθ f)⟩

/-- Weak orbital density obtained from small Hilbert realizations holds in any
Hilbert-space universe. -/
theorem NormOneOrbitalInTemperedTraceClosure.of_smallHilbert (χ : Subgroup.center G →* ℂˣ)
    {μ : Measure G₁} {γ : G} {ν : Measure (orbitalQuotient D γ)}
    (density : NormOneOrbitalInTemperedTraceClosure.{u,v,w,0} D C χ μ γ ν) :
    NormOneOrbitalInTemperedTraceClosure.{u,v,w,h} D C χ μ γ ν :=
  closure_mono (Submodule.span_mono
    (normOneTemperedTraceFunctions_subset_ulift D C χ μ)) density

end Langlands.Shimura.KottwitzReal
