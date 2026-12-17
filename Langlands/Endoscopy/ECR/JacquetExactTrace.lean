import Langlands.Endoscopy.ECR.JacquetOnCharacters
import Langlands.Representation.Parabolic.NormalizedJacquetExactnessProof

/-! # Equivariant exactness and the symmetric Jacquet trace -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear MeasureTheory BaseChange HarmonicAnalysis TwistedExtension
universe u v w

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

variable {A B C : SmoothRep.{0,v,w} ℂ (GeneralLinear (d+m+d) E.Carrier)}

/-- The normalized quotient map in symmetric product coordinates. -/
def jacquetMap (i : A.representation.IntertwiningMap B.representation) :
    (jacquet hd 𝒟 A).representation.IntertwiningMap (jacquet hd 𝒟 B).representation :=
  let j := (𝒟).normalizedJacquetMap (blocks hd m) i
  ⟨j.toLinearMap, fun x => LinearMap.ext (j.isIntertwining _ _ ((coordinates hd E.Carrier m).symm x))⟩

theorem jacquetMap_exact (i : A.representation.IntertwiningMap B.representation)
    (q : B.representation.IntertwiningMap C.representation)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (he : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap) :
    Function.Injective (jacquetMap hd i) ∧
      LinearMap.range (jacquetMap hd i).toLinearMap = LinearMap.ker (jacquetMap hd q).toLinearMap ∧
      Function.Surjective (jacquetMap hd q) :=
  (𝒟).normalizedJacquetMap_exact (blocks hd m) i q B.isSmooth hi hq he

theorem jacquetMap_comm (T : TwistedExtension θ A.representation)
    (U : TwistedExtension θ B.representation)
    (i : A.representation.IntertwiningMap B.representation) (h : ∀ v, U.op (i v) = i (T.op v)) :
    (jacquetExtension hd 𝒟 σ hσ hc B U).op.toLinearMap ∘ₗ (jacquetMap hd i).toLinearMap =
      (jacquetMap hd i).toLinearMap ∘ₗ (jacquetExtension hd 𝒟 σ hσ hc A T).op.toLinearMap := by
  apply LinearMap.ext
  intro x
  obtain ⟨v,rfl⟩ := (blocks hd m).jacquetMk_surjective A.representation x
  exact congrArg ((blocks hd m).jacquetMk B.representation) (h v)

variable [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]

/-- Additivity for actual equivariant short exact sequences, without any splitting. -/
theorem jacquetTrace_shortExact (T : TwistedExtension θ A.representation)
    (U : TwistedExtension θ B.representation) (V : TwistedExtension θ C.representation)
    (ha : A.HasFiniteLength) (hb : B.HasFiniteLength) (hc' : C.HasFiniteLength)
    (i : A.representation.IntertwiningMap B.representation)
    (q : B.representation.IntertwiningMap C.representation)
    (hi : Function.Injective i) (hq : Function.Surjective q)
    (he : LinearMap.range i.toLinearMap = LinearMap.ker q.toLinearMap)
    (hiT : ∀ v, U.op (i v) = i (T.op v)) (hqT : ∀ v, V.op (q v) = q (U.op v)) :
    jacquetTrace σ hσ hc hd ν U hb =
      jacquetTrace σ hσ hc hd ν T ha + jacquetTrace σ hσ hc hd ν V hc' := by
  obtain ⟨hi',he',hq'⟩ := jacquetMap_exact hd i q hi hq he
  exact twistedDistribution_shortExact ν (jacquet_admissible hd 𝒟 A ha)
    (jacquet_admissible hd 𝒟 B hb) (jacquet_admissible hd 𝒟 C hc')
    (jacquetMap hd i) (jacquetMap hd q) hi' hq' he'
    (jacquetExtension hd 𝒟 σ hσ hc A T).op.toLinearMap
    (jacquetExtension hd 𝒟 σ hσ hc B U).op.toLinearMap
    (jacquetExtension hd 𝒟 σ hσ hc C V).op.toLinearMap
    (jacquetMap_comm σ hσ hc hd T U i hiT) (jacquetMap_comm σ hσ hc hd U V q hqT).symm

end Langlands.Endoscopy.ECR.SymmetricBlocks
