import Langlands.Endoscopy.ECR.SegmentInterior
import Langlands.Endoscopy.ECR.DerivativeExtension
import Langlands.Representation.Classification.SegmentSocleDecreasingHead

/-! # The one-step derivative on any realization of the interior -/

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
local notation "M" => GeneralLinear m E.Carrier

theorem SegmentModel.equiv_of_seg_eq {A B : SmoothRep.{0,v,max v w} ℂ (GeneralLinear m E.Carrier)}
    (X : SegmentModel.{v,w} ({} : E.TopologicalData) A)
    (Y : SegmentModel.{v,w} ({} : E.TopologicalData) B) (he : X.seg = Y.seg) :
    Nonempty (A.representation.Equiv B.representation) := by
  obtain ⟨Δ,rfl,hX⟩ := X
  obtain ⟨Γ,hd,hY⟩ := Y
  change Δ = Γ at he
  subst Γ
  have hg := (Classification.segmentWeakQuotientHeadUpgrade E 𝒟
    (Classification.segmentSpecialConstituentExistence.{v,max v w} E 𝒟) Δ B).mp hY
  obtain ⟨ρ,hρ,hg⟩ := hg
  obtain ⟨hi,q,hq⟩ := ((𝒟).isSegmentQuotient_iff Δ A ρ hρ).mp hX
  exact hg.nonempty_equiv_of_quotient hi q hq

theorem SegmentInterior.class_eq {Δ : (𝒟).Segment.{max v w,v}}
    (X Y : SegmentInterior.{v,w} Δ m) : simpleClass X.value = simpleClass Y.value := by
  rcases X.description with ⟨hx,rfl,hX⟩ | ⟨L,hl,hL⟩
  · rcases Y.description with ⟨_,_,hY⟩ | ⟨R,hr,_⟩
    · exact congrArg simpleClass ((show X.value = emptyMiddle.{v,w} E from hX).trans
        (show Y.value = emptyMiddle.{v,w} E from hY).symm)
    · have := R.seg.length_pos
      omega
  · rcases Y.description with ⟨hy,_⟩ | ⟨R,hr,hR⟩
    · have := L.seg.length_pos
      omega
    have he : L.seg = R.seg := by
      have hb := hL.trans hR.symm
      have hn : L.seg.length = R.seg.length := by omega
      generalize L.seg = l, R.seg = r at hb hn ⊢
      cases l
      cases r
      congr
    exact ofRepresentation_eq_of_equiv _ _ (L.equiv_of_seg_eq R he).some

variable {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (hs : IsSupercuspidal τ) (hi : τ.IsIrreducible) (hd : 0 < d)
    {U : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (d+m+d) E.Carrier)}
    (J : SegmentModel.{v,w} ({} : E.TopologicalData) U)

local notation "δ" => ordinaryDerivative (E := E) σ τ hd m (ofRepresentation U J.finite)
local notation "hit" => Endpoints (E := E) σ τ J.seg
variable (C : SegmentInterior.{v,w} J.seg m)

include hσ hc hs hi in
theorem SegmentModel.ordinary_eq_interior (h : hit) : δ = simpleClass C.value := by
  obtain ⟨X,hX⟩ := J.ordinary_interior σ hσ hc τ hs hi hd h
  exact hX.trans (X.class_eq C)

variable [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) U.representation)

/-- The selected involution on any realization of the open interior. -/
def SegmentModel.interiorExtension (h : hit) :
    TwistedExtension (glTwist σ m hσ) C.value.obj.representation :=
  derivativeExtension σ hσ hc τ hs.1 hi hd U T J.finite C.value
    (J.ordinary_eq_interior σ hσ hc τ hs hi hd C h)

variable (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
    (μ : Measure (GeneralLinear m E.Carrier)) [μ.IsHaarMeasure]

theorem SegmentModel.twisted_ne_zero_iff : derivative σ hσ hc τ hs.1 hi ν μ hd U T J.finite ≠ 0 ↔ hit := by
  refine ⟨fun h => by_contra fun hn => h (J.twisted_of_miss σ hσ hc τ hs hi hd T hn ν μ),fun h => ?_⟩
  obtain ⟨X,hX⟩ := J.ordinary_interior σ hσ hc τ hs hi hd h
  exact derivative_ne_zero_of_ordinary_simple σ hσ hc τ hs.1 hi hd U T J.finite X.value hX ν μ

theorem SegmentModel.twisted_eq_iff (W : TwistedExtension (glTwist σ m hσ) C.value.obj.representation) :
    derivative σ hσ hc τ hs.1 hi ν μ hd U T J.finite = twistedDistribution μ C.value.obj.representation C.value.property.2 W.op.toLinearMap ↔
      ∃ h : hit, J.interiorExtension σ hσ hc τ hs hi hd C T h = W := by
  have he (h : hit) := derivative_eq_iff σ hσ hc τ hs.1 hi hd U T J.finite C.value
    (J.ordinary_eq_interior σ hσ hc τ hs hi hd C h) ν μ W
  refine ⟨fun ht => ?_,fun ⟨h,hw⟩ => (he h).mpr hw⟩
  have hn := W.trace_ne_zero (continuous_glTwist σ m hσ hc) (glTwist_glTwist σ m hσ)
    C.value.property.2 C.value.property.1 μ
  have h := (J.twisted_ne_zero_iff σ hσ hc τ hs hi hd T ν μ).mp (ht ▸ hn)
  exact ⟨h,(he h).mp ht⟩

end Langlands.Endoscopy.ECR.SymmetricBlocks
