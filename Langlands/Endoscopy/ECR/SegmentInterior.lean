import Langlands.Endoscopy.ECR.SegmentEndpoints

/-! # The actual interior after removing both cuspidal endpoints -/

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

/-- The quotient on the open interior of the segment, with the trivial line for
an empty interior. -/
structure SegmentInterior (Δ : (𝒟).Segment.{max v w,v}) (m : ℕ) where
  value : Simple.{v,max v w} (GeneralLinear m E.Carrier)
  description : (Δ.length = 2 ∧ ∃ h : m = 0, (h ▸ value) = emptyMiddle.{v,w} E) ∨
    ∃ C : SegmentModel.{v,w} 𝒟 value.obj, C.seg.length + 2 = Δ.length ∧ C.seg.base = Δ.member 1

variable {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (hs : IsSupercuspidal τ) (hi : τ.IsIrreducible) (hd : 0 < d)
    {U : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (d+m+d) E.Carrier)}
    (J : SegmentModel.{v,w} ({} : E.TopologicalData) U)

local notation "δ" => ordinaryDerivative (E := E) σ τ hd m (ofRepresentation U J.finite)
local notation "hit" => Endpoints (E := E) σ τ J.seg

include hσ hc hs hi in
theorem SegmentModel.ordinary_interior (h : hit) :
    ∃ C : SegmentInterior.{v,w} J.seg m, δ = simpleClass C.value := by
  obtain ⟨P⟩ := J.pieces_of_rank hd h.2.some.rank
  have hq : P.q = 1 := Nat.eq_of_mul_eq_mul_left J.seg.rank_pos
    (P.outerRank.symm.trans (h.2.some.rank.symm.trans (Nat.mul_one _).symm))
  have hl := P.total
  rw [hq] at hl
  refine ⟨⟨P.middle,?_⟩,(P.toPair.ordinary σ hσ hc τ hs.1 hi J.finite).trans
    (ite_eq_left ((P.outer_iff σ hσ hc τ hs hi).mpr h))⟩
  rcases P.interior with ⟨hm,hv⟩ | ⟨C,ht,hb⟩
  · have ht : P.t = 0 := (Nat.mul_eq_zero.mp (P.middleRank.symm.trans hm)).resolve_left
      J.seg.rank_pos.ne'
    exact Or.inl ⟨by omega,hm,hv⟩
  · exact Or.inr ⟨C,by omega,by rw [hb,hq]⟩

include hσ hc hs hi in
theorem SegmentModel.ordinary_of_miss (h : ¬ hit) : δ = 0 := by
  rcases J.pieces hd with hz | ⟨P⟩
  · rw [ordinaryDerivative, LinearMap.comp_apply, jacquetK0_class,
      SmoothRep.IrreducibleGrothendieckProof.ofRepresentation_eq_zero_of_subsingleton, map_zero]
  obtain ⟨P⟩ := P
  exact (P.toPair.ordinary σ hσ hc τ hs.1 hi J.finite).trans
    (ite_eq_right (mt (P.outer_iff σ hσ hc τ hs hi).mp h))

include hσ hc hs hi in
/-- The integral length of the ordinary projected class is the indicator of the
ordered cuspidal endpoint condition. -/
theorem SegmentModel.ordinary_length : (total M).onK0 δ = if hit then 1 else 0 := by
  split
  next h =>
    obtain ⟨C,hC⟩ := J.ordinary_interior σ hσ hc τ hs hi hd h
    rw [hC,total_simple]
  next h => rw [J.ordinary_of_miss σ hσ hc τ hs hi hd h,map_zero]

include hσ hc hs hi in
theorem SegmentModel.ordinary_ne_zero_iff : δ ≠ 0 ↔ hit := by
  constructor
  · exact fun h => by_contra fun he => h (J.ordinary_of_miss σ hσ hc τ hs hi hd he)
  · intro h hz
    have hk := J.ordinary_length σ hσ hc τ hs hi hd
    rw [hz,map_zero,ite_eq_left h] at hk
    exact zero_ne_one hk

variable [MeasurableSpace (Product d m E.Carrier)] [BorelSpace (Product d m E.Carrier)]
    [MeasurableSpace (GeneralLinear m E.Carrier)] [BorelSpace (GeneralLinear m E.Carrier)]
    (T : TwistedExtension (glTwist σ (d+m+d) hσ) U.representation)

/-- The derivative is the twisted distribution of one extension on the shortened
segment, simultaneously for all choices of measures. -/
theorem SegmentModel.twisted_interior (h : hit) :
    ∃ C : SegmentInterior.{v,w} J.seg m, δ = simpleClass C.value ∧
      ∃ V : TwistedExtension (glTwist σ m hσ) C.value.obj.representation,
        ∀ (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
          (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant],
          derivative σ hσ hc τ hs.1 hi ν μ hd U T J.finite =
            twistedDistribution μ C.value.obj.representation C.value.property.2 V.op.toLinearMap := by
  obtain ⟨C,hC⟩ := J.ordinary_interior σ hσ hc τ hs hi hd h
  exact ⟨C,hC,exists_extension_of_ordinary_simple σ hσ hc τ hs.1 hi hd U T J.finite C.value hC⟩

theorem SegmentModel.twisted_of_miss (h : ¬ hit)
    (ν : Measure (Product d m E.Carrier)) [ν.IsHaarMeasure]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] [μ.IsMulLeftInvariant] :
    derivative σ hσ hc τ hs.1 hi ν μ hd U T J.finite = 0 :=
  derivative_of_ordinary_zero σ hσ hc τ hs.1 hi hd U T J.finite ν μ
    (J.ordinary_of_miss σ hσ hc τ hs hi hd h)

end Langlands.Endoscopy.ECR.SymmetricBlocks
