import Langlands.Endoscopy.ECR.JacquetSeriesTrace
import Langlands.Endoscopy.ECR.DerivativeOnCharacters

/-! # The twisted derivative between spaces of finite characters -/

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
    (hd : 0 < d) [MeasurableSpace (GeneralLinear (d+m+d) E.Carrier)]
    [BorelSpace (GeneralLinear (d+m+d) E.Carrier)]
    (η : Measure (GeneralLinear (d+m+d) E.Carrier)) [η.IsHaarMeasure]

local notation "G" => GeneralLinear (d+m+d) E.Carrier
local notation "θ" => glTwist σ (d+m+d) hσ

/-- A finite-length character as a vector in the span of irreducible twisted characters. -/
def finiteCharacter {n : ℕ} [MeasurableSpace (GeneralLinear n E.Carrier)]
    [BorelSpace (GeneralLinear n E.Carrier)] (ω : Measure (GeneralLinear n E.Carrier))
    [IsFiniteMeasureOnCompacts ω] [ω.IsMulLeftInvariant]
    {B : SmoothRep.{0,v,w} ℂ (GeneralLinear n E.Carrier)}
    (T : TwistedExtension (glTwist σ n hσ) B.representation) (hf : B.HasFiniteLength) :
    traceSpan.{v,w} (glTwist σ n hσ) ω :=
  let hb := (finiteLengthAdmissibility E {}).1 _ B hf
  ⟨twistedDistribution ω B.representation hb T.op.toLinearMap, trace_mem ω T hb hf⟩

/-- Restrict both the source and target to finite twisted characters. -/
def finiteDerivative : traceSpan.{v,w} θ η →ₗ[ℂ] traceSpan.{v,w} (glTwist σ m hσ) μ :=
  (characterDerivative.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η).restrict
    (characterDerivative_mapsTo.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η)

theorem finiteDerivative_independent (ν' : Measure (Product d m E.Carrier)) [ν'.IsHaarMeasure] :
    finiteDerivative.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η =
      finiteDerivative.{u,v,w,r} σ hσ hc τ ha hi ν' μ hd η := by
  exact LinearMap.ext fun x => Subtype.ext
    (characterDerivative_independent.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η ν' x.property)

variable {A : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier)}
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) A.representation)
    (hf : A.HasFiniteLength)

/-- The character formula without an irreducibility hypothesis on the input. -/
theorem characterDerivative_finite (hb : A.IsAdmissible) :
    characterDerivative.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η
        (twistedDistribution η A.representation hb T.op.toLinearMap) =
      derivative σ hσ hc τ ha hi ν μ hd A T hf := by
  rw [characterDerivative, LinearMap.comp_apply,
    JacquetOperator.onFinite σ hσ hc hd ν _ T hb hf]
  rfl

theorem finiteDerivative_character :
    (finiteDerivative.{u,v,w,r} σ hσ hc τ ha hi ν μ hd η
      (finiteCharacter σ hσ η T hf)).val = derivative σ hσ hc τ ha hi ν μ hd A T hf :=
  characterDerivative_finite σ hσ hc τ ha hi ν μ hd η T hf
    ((finiteLengthAdmissibility E {}).1 _ A hf)

omit [MeasurableSpace (GeneralLinear (d+m+d) E.Carrier)]
  [BorelSpace (GeneralLinear (d+m+d) E.Carrier)]

/-- A series of the original representation can be used before taking any Jacquet module. -/
theorem derivative_source_series {f b} (s : Series A T f b) :
    derivative σ hσ hc τ ha hi ν μ hd A T hf = ∑ i : Fin f.length,
      derivative σ hσ hc τ ha hi ν μ hd (f.get i).rep (f.get i).twist
        (SmoothRep.hasFiniteLength_of_isIrreducible (f.get i).simple) := by
  change (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).eval
    (jacquetTrace σ hσ hc hd ν T hf) = _
  rw [jacquetTrace_series σ hσ hc hd ν s hf, map_sum]
  rfl

theorem derivative_shortExact {B C : SmoothRep.{0,v,w} ℂ G}
    (U : TwistedExtension θ B.representation) (V : TwistedExtension θ C.representation)
    (hb : B.HasFiniteLength) (hg : C.HasFiniteLength)
    (i : A.representation.IntertwiningMap B.representation)
    (q : B.representation.IntertwiningMap C.representation)
    (hi' : Function.Injective i) (hq : Function.Surjective q)
    (he : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap)
    (hiT : ∀ v, U.op (i v) = i (T.op v)) (hqT : ∀ v, V.op (q v) = q (U.op v)) :
    derivative σ hσ hc τ ha hi ν μ hd B U hb =
      derivative σ hσ hc τ ha hi ν μ hd A T hf + derivative σ hσ hc τ ha hi ν μ hd C V hg := by
  change (selector.{u,v,w,r} σ hσ hc τ ha hi ν μ).eval
    (jacquetTrace σ hσ hc hd ν U hb) = _
  rw [jacquetTrace_shortExact σ hσ hc hd ν T U V hf hb hg i q hi' hq he hiT hqT,map_add]
  rfl

end Langlands.Endoscopy.ECR.SymmetricBlocks
