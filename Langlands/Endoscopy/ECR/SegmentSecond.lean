import Langlands.Endoscopy.ECR.InteriorExtension
import Langlands.Endoscopy.ECR.DerivativeOnCharacters
import Langlands.Representation.Classification.SegmentTensorStabilizerProof

/-! # Vanishing of the second derivative on segment quotients -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear OrdinarySelection MeasureTheory HarmonicAnalysis BaseChange MixedProductTensor
open SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical
universe u v w r

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {d m p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}
    [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]

local notation "𝒟" => ({} : E.TopologicalData)
open TwistedExtension

/-- An actual test can realize at most one cuspidal datum in each carrier universe. -/
theorem CuspidalRealization.datum_eq {C D : (𝒟).CuspidalDatum.{w,v}}
    {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ (GeneralLinear d E.Carrier) V}
    (X : CuspidalRealization C ρ) (Y : CuspidalRealization D ρ) : C = D := by
  obtain ⟨a,ha,c⟩ := C
  obtain ⟨b,hb,f⟩ := D
  obtain ⟨A,hA,ea,e⟩ := X
  obtain ⟨B,hB,eb,g⟩ := Y
  change a = d at ea
  change b = d at eb
  subst a b
  have he : A.obj.representation.Equiv B.obj.representation := e.trans g.symm
  have hi := (SupercuspidalRep.isoClass_eq_iff A B).mpr ⟨SupercuspidalRep.isoMk (SmoothRep.mkIso he)⟩
  have h : c = f := (show A.isoClass = c from hA).symm.trans (hi.trans hB)
  subst f
  rfl

variable {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (hs : IsSupercuspidal τ) (hi : τ.IsIrreducible) (hd : 0 < d)
    {U : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (d+(d+m+d)+d) E.Carrier)}
    (J : SegmentModel.{v,w} ({} : E.TopologicalData) U)

local notation "hit" => Endpoints (E := E) σ τ J.seg

theorem SegmentInterior.miss (h : hit) (C : SegmentInterior.{v,w} J.seg (d+m+d)) (hd : 0 < d) :
    ∃ L : SegmentModel.{v,w} 𝒟 C.value.obj, ¬ Endpoints (E := E) σ τ L.seg := by
  rcases C.description with ⟨_,hz,_⟩ | ⟨L,_,hl⟩
  · omega
  refine ⟨L,fun hs => ?_⟩
  have hb := hs.2.some.datum_eq h.2.some
  have he : J.seg.member 1 = J.seg.member 0 := hl.symm.trans (hb.trans J.seg.member_zero.symm)
  exact one_ne_zero (Classification.segment_member_injective E 𝒟 J.seg he)

include hσ hc hs hi in
theorem SegmentModel.ordinary_twice :
    ordinaryDerivative (E := E) σ τ hd m
      (ordinaryDerivative (E := E) σ τ hd (d+m+d) (ofRepresentation U J.finite)) = 0 := by
  by_cases h : hit
  · obtain ⟨C,hC⟩ := J.ordinary_interior σ hσ hc τ hs hi hd h
    obtain ⟨L,hL⟩ := C.miss σ τ J h hd
    rw [hC]
    exact L.ordinary_of_miss σ hσ hc τ hs hi hd hL
  · rw [J.ordinary_of_miss σ hσ hc τ hs hi hd h,map_zero]

variable [MeasurableSpace (Product d (d+m+d) E.Carrier)] [BorelSpace (Product d (d+m+d) E.Carrier)]
    [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    [MeasurableSpace (GeneralLinear (d+(d+m+d)+d) E.Carrier)]
    [BorelSpace (GeneralLinear (d+(d+m+d)+d) E.Carrier)]
    [MeasurableSpace (GeneralLinear (d+m+d) E.Carrier)] [BorelSpace (GeneralLinear (d+m+d) E.Carrier)]
    [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    (ν : Measure (Product d (d+m+d) E.Carrier)) [ν.IsHaarMeasure]
    (ν' : Measure (Product d m E.Carrier)) [ν'.IsHaarMeasure]
    (η : Measure (GeneralLinear (d+(d+m+d)+d) E.Carrier)) [η.IsHaarMeasure]
    (ξ : Measure (GeneralLinear (d+m+d) E.Carrier)) [ξ.IsHaarMeasure]
    (μ : Measure (GeneralLinear m E.Carrier)) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant]

local notation "θ" => glTwist σ (d+(d+m+d)+d) hσ

/-- The span of twisted characters of single segment quotients in the indicated rank. -/
def segmentSpan {n : ℕ} [MeasurableSpace (GeneralLinear n E.Carrier)]
    [BorelSpace (GeneralLinear n E.Carrier)] (ω : Measure (GeneralLinear n E.Carrier))
    [ω.IsHaarMeasure] : Submodule ℂ (Distribution (GeneralLinear n E.Carrier)) :=
  Submodule.span ℂ {x | ∃ A : Fixed.{v,max v w} (glTwist σ n hσ),
    Nonempty (SegmentModel.{v,w} 𝒟 A.rep) ∧ x = A.trace ω}

include J in
theorem SegmentModel.twisted_twice (T : TwistedExtension θ U.representation) (hu : U.IsAdmissible) :
    characterDerivative.{u,v,max v w,r} σ hσ hc τ hs.1 hi ν' μ hd ξ
      (characterDerivative.{u,v,max v w,r} σ hσ hc τ hs.1 hi ν ξ hd η
        (twistedDistribution η U.representation hu T.op.toLinearMap)) = 0 := by
  rw [characterDerivative_simple _ _ _ _ _ _ _ _ _ _ U T hu J.simple]
  by_cases h : hit
  · obtain ⟨C,_,V,hV⟩ := J.twisted_interior σ hσ hc τ hs hi hd T h
    obtain ⟨L,hL⟩ := C.miss σ τ J h hd
    rw [hV ν ξ,characterDerivative_simple _ _ _ _ _ _ _ _ _ _ _ _ _ C.value.property.1]
    exact L.twisted_of_miss σ hσ hc τ hs hi hd V hL ν' μ
  · rw [J.twisted_of_miss σ hσ hc τ hs hi hd T h ν ξ,map_zero]

theorem segmentSpan_le_ker : segmentSpan.{u,v,w} (E := E) σ hσ η ≤ LinearMap.ker
    ((characterDerivative.{u,v,max v w,r} σ hσ hc τ hs.1 hi ν' μ hd ξ).comp
      (characterDerivative.{u,v,max v w,r} σ hσ hc τ hs.1 hi ν ξ hd η)) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨A,⟨X⟩,rfl⟩
  exact X.twisted_twice σ hσ hc τ hs hi hd ν ν' η ξ μ A.twist A.adm

end Langlands.Endoscopy.ECR.SymmetricBlocks
