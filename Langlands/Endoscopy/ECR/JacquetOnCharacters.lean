import Langlands.Endoscopy.ECR.TwistedSpan
import Langlands.Endoscopy.ECR.SymmetricJacquet
import Langlands.Representation.CuspidalSupport.JacquetLengthDetector
import Langlands.Representation.Smooth.IrreducibleRealization

/-! # Symmetric normalized Jacquet restriction on twisted characters -/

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
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    (hd : 0 < d)

local notation "𝒟" => ({} : E.TopologicalData)
local notation "G" => GeneralLinear (d+m+d) E.Carrier
local notation "P" => Product d m E.Carrier
local notation "θ" => glTwist σ (d+m+d) hσ

variable [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
    {A B : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier)}

/-- Trace on the symmetric product Levi before outer selection. -/
def jacquetTrace (T : TwistedExtension θ A.representation) (hf : A.HasFiniteLength) :
    Distribution P :=
  twistedDistribution ν (jacquet hd 𝒟 A).representation (jacquet_admissible hd 𝒟 A hf)
    (jacquetExtension hd 𝒟 σ hσ hc A T).op.toLinearMap

theorem jacquetTrace_scale (T : TwistedExtension θ A.representation) (hf : A.HasFiniteLength)
    (U : TwistedExtension θ B.representation) (hg : B.HasFiniteLength)
    (e : A.representation.Equiv B.representation) (z : ℂ)
    (he : ∀ v, e (T.op v) = z • U.op (e v)) :
    jacquetTrace σ hσ hc hd ν T hf = z • jacquetTrace σ hσ hc hd ν U hg := by
  let j := CuspidalSupport.JacquetLength.normalizedJacquetEquiv 𝒟 (blocks hd m) e
  let q : (jacquet hd 𝒟 A).representation.Equiv (jacquet hd 𝒟 B).representation :=
    Representation.Equiv.mk j.toLinearEquiv (fun x =>
      LinearMap.ext (j.toIntertwiningMap.isIntertwining _ _ ((coordinates hd E.Carrier m).symm x)))
  apply (jacquetExtension hd 𝒟 σ hσ hc A T).trace_scale
    (jacquetExtension hd 𝒟 σ hσ hc B U) q ν _ _
  intro x
  obtain ⟨v,rfl⟩ := (blocks hd m).jacquetMk_surjective A.representation x
  change (blocks hd m).jacquetMk B.representation (e (T.op v)) =
    z • (blocks hd m).jacquetMk B.representation (U.op (e v))
  rw [he,map_smul]

variable [MeasurableSpace (GeneralLinear (d+m+d) E.Carrier)]
    [BorelSpace (GeneralLinear (d+m+d) E.Carrier)]
    (η : Measure (GeneralLinear (d+m+d) E.Carrier)) [η.IsHaarMeasure]

/-- Only the restriction of this operator to the finite twisted character span is prescribed. -/
structure JacquetOperator where
  eval : Distribution G →ₗ[ℂ] Distribution P
  fixed : ∀ X : Fixed.{v,w} θ, eval (X.trace η) =
    jacquetTrace σ hσ hc hd ν X.twist (SmoothRep.hasFiniteLength_of_isIrreducible X.simple)

namespace JacquetOperator

def ofSymmetric : JacquetOperator.{u,v,w} σ hσ hc hd ν η := by
  have h := Fixed.exists_linear η (continuous_glTwist σ (d+m+d) hσ hc)
    (glTwist_glTwist σ (d+m+d) hσ)
    (fun X : Fixed.{v,w} θ => jacquetTrace σ hσ hc hd ν X.twist
      (SmoothRep.hasFiniteLength_of_isIrreducible X.simple))
    (fun X Y e z he => jacquetTrace_scale σ hσ hc hd ν X.twist _ Y.twist _ e z he)
  exact ⟨h.choose,h.choose_spec⟩

variable {σ hσ hc hd ν η} (L : JacquetOperator.{u,v,w} σ hσ hc hd ν η)

theorem eqOn (K : JacquetOperator.{u,v,w} σ hσ hc hd ν η) :
    Set.EqOn L.eval K.eval (traceSpan.{v,w} θ η) := by
  apply LinearMap.eqOn_span'
  rintro _ ⟨X,rfl⟩
  exact (L.fixed X).trans (K.fixed X).symm

theorem mapsTo : Set.MapsTo L.eval (traceSpan.{v,w} θ η)
    (traceSpan.{v,w} (productTwist σ hσ d m) ν) := by
  change traceSpan.{v,w} θ η ≤ (traceSpan.{v,w} (productTwist σ hσ d m) ν).comap L.eval
  apply Submodule.span_le.mpr
  rintro _ ⟨X,rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap,L.fixed]
  exact trace_mem ν (jacquetExtension hd 𝒟 σ hσ hc X.rep X.twist) _
    (jacquet_finite hd 𝒟 X.rep (SmoothRep.hasFiniteLength_of_isIrreducible X.simple))

end JacquetOperator
end Langlands.Endoscopy.ECR.SymmetricBlocks
