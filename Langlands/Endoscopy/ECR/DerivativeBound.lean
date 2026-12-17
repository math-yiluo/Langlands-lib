import Langlands.Endoscopy.ECR.SelectionBound
import Langlands.Endoscopy.ECR.FiniteDerivative
import Langlands.Endoscopy.ECR.OrdinaryDerivative

/-! # The ordinary trace bound under the symmetric derivative -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m : ℕ} {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible)
variable [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
    (μ : Measure (GeneralLinear m E.Carrier)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d)

open OrdinarySelection SmoothRep.FiniteLengthGrothendieckGroup
local notation "𝒟" => ({} : E.TopologicalData)
local notation "G" => GeneralLinear (d+m+d) E.Carrier
local notation "θ" => glTwist σ (d+m+d) hσ

/-- The selector in the outer model used by the ordinary derivative. -/
def dualSelector : Selector.{v,v,w,w,w,r} (glTwist σ m hσ) ν μ
    (dualFlip σ hσ (pinnedDualEquiv σ hσ τ hd ha hi))
    (dualOuter_properties (E := E) σ hσ hc τ ha hi hd).1
    (dualOuter_properties (E := E) σ hσ hc τ ha hi hd).2 :=
  (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).changeOuter
    (outerEquiv σ hσ (pinnedDualEquiv σ hσ τ hd ha hi))

/-- Compute an ordinary bound on the derivative directly from the underlying representation. -/
theorem derivative_bound (A : SmoothRep.{0,v,w} ℂ G) (T : TwistedExtension θ A.representation)
    (hf : A.HasFiniteLength) :
    TraceBound (glTwist σ m hσ) μ (ordinaryDerivative (E := E) σ τ hd m (ofRepresentation A hf))
      (derivative σ hσ hc τ ha hi ν μ hd A T hf) := by
  rw [ordinaryDerivative, LinearMap.comp_apply, jacquetK0_class]
  exact TraceBound.select (dualSelector.{u,v,w,r} σ hσ hc τ ha hi ν μ hd)
    (TraceBound.actual (B := jacquet hd 𝒟 A) (jacquetExtension hd 𝒟 σ hσ hc A T)
      (jacquet_admissible hd 𝒟 A hf) (jacquet_finite hd 𝒟 A hf))

variable [MeasurableSpace (GeneralLinear (d+m+d) E.Carrier)]
    [BorelSpace (GeneralLinear (d+m+d) E.Carrier)]
    (η : Measure (GeneralLinear (d+m+d) E.Carrier)) [η.IsHaarMeasure]

/-- Simultaneous differentiation preserves the bound, including on unrealized sums. -/
theorem characterDerivative_bound {c : SmoothRep.FiniteLengthGrothendieckGroup.{0,v,w} ℂ G}
    {f : Distribution G} (h : TraceBound θ η c f) :
    TraceBound (glTwist σ m hσ) μ (ordinaryDerivative (E := E) σ τ hd m c)
      (characterDerivative.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η f) := by
  induction h with
  | zero => rw [map_zero,map_zero]; exact .zero
  | silent Y =>
    let hf := SmoothRep.hasFiniteLength_of_isIrreducible Y.property.1
    rw [map_zero,ordinaryDerivative, LinearMap.comp_apply, simpleClass, jacquetK0_class]
    have hz := TraceBound.select (dualSelector.{u,v,w,r} σ hσ hc τ ha hi ν μ hd)
      (TraceBound.silent_class (B := jacquet hd 𝒟 Y.obj) (jacquet_admissible hd 𝒟 Y.obj hf)
        (jacquet_finite hd 𝒟 Y.obj hf))
    rw [map_zero] at hz
    exact hz
  | fixed Y T =>
    let hf := SmoothRep.hasFiniteLength_of_isIrreducible Y.property.1
    rw [characterDerivative_finite σ hσ hc τ ha hi ν μ hd η (A := Y.obj) T hf]
    exact derivative_bound σ hσ hc τ ha hi ν μ hd Y.obj T hf
  | add _ _ ih ik => rw [map_add,map_add]; exact ih.add ik

end Langlands.Endoscopy.ECR.SymmetricBlocks
