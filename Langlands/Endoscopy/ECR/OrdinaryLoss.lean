import Langlands.Endoscopy.ECR.NestedTensor
import Langlands.HarmonicAnalysis.AdditiveCharacterExists

/-! # Ordinary Jacquet derivatives of products of segment heads -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open GeneralLinear Aubert Aubert.SegmentEndDerivation Aubert.LanglandsHeadDuality EndpointProduct
open PadicField.TopologicalData DirectSum SmoothRep.FiniteLengthGrothendieckGroup
universe u v w r

variable {d m n p : ℕ} [Fact p.Prime] {E : PadicField.{v} p}

section HeadProduct
variable {T : E.TopologicalData} (B : T.SegmentProductDatum.{max v w,v} n) (hB : B.HasSegmentHeads)

include hB in
theorem headProduct_length : letI := T.topology; B.induced.HasFiniteLength :=
  hasFiniteLength_induced_of_irreducible E T B fun i => isIrreducible_of_isSegmentHead E T (hB i)

/-- The finite-length class of normalized induction of a sequence of segment
heads. This includes the empty product. -/
def headProductClass : letI := T.topology; Classes.{v,max v w} E n :=
  letI := T.topology
  ofRepresentation B.induced (headProduct_length B hB)

end HeadProduct

variable [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
    [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]
    {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (ha : IsAdmissible τ) (hi : τ.IsIrreducible) (hd : 0 < d)

local notation "𝒟" => ({} : E.TopologicalData)
local notation "ι" => gradedInclusion E 𝒟
local notation "J" => gradedOrdinary (E := E) σ τ hd

/-- The component convention for a homogeneous input of sufficient rank. -/
theorem gradedOrdinary_inclusion (x : Classes.{v,max v w} E (d+m+d)) :
    J (ι (d+m+d) x) = ι m (ordinaryDerivative (E := E) σ τ hd m x) := by
  apply DirectSum.ext_component ℤ
  intro j
  rw [component_gradedOrdinary]
  by_cases he : m = j
  · subst j
    simp only [gradedInclusion,component.lof_self]
  · simp only [gradedInclusion,component.of,dite_eq_right he,
      dite_eq_right (show d+m+d ≠ d+j+d by omega),map_zero]

theorem gradedOrdinary_of_lt (h : n < d+d) (x : Classes.{v,max v w} E n) :
    J (ι n x) = 0 := by
  apply DirectSum.ext_component ℤ
  intro j
  rw [component_gradedOrdinary,gradedInclusion,component.of,dite_eq_right (by omega),map_zero,map_zero]

variable {Δ : ({} : E.TopologicalData).Segment.{max v w,v}} (he : Endpoints (E := E) σ τ Δ)

include hσ hc ha hi he in
/-- Identification of the two operators on the entire graded group. -/
theorem gradedOrdinary_eq_pairedLoss (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter E.Carrier)
    (hx : BinaryProductExactnessStatement.{v,w} E 𝒟) (hl : GradedInductionRingLawsStatement E 𝒟 hx) :
    J = pairedLoss E 𝒟 ψ hx hl Δ := by
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  change J (ι i x) = pairedLoss E 𝒟 ψ hx hl Δ (ι i x)
  by_cases h : i < d+d
  · obtain ⟨⟨h₁⟩,⟨h₂⟩⟩ := he
    rw [gradedOrdinary_of_lt σ τ hd h,pairedLoss_of_lt 𝒟 ψ hx hl Δ
      (show i < Δ.last.rank + Δ.base.rank by rw [h₁.rank,h₂.rank]; exact h)]
  obtain ⟨b,rfl⟩ : ∃ b, i = d+b+d := ⟨i-(d+d),by omega⟩
  rw [gradedOrdinary_inclusion]
  symm
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exact pairedLoss_terminal σ hσ hc τ ha hi hd ψ hx hl he x
  · exact pairedLoss_positive hd hb σ hσ hc τ ha hi ψ hx hl he x

include hσ hc ha hi he in
/-- Differentiation in the segment polynomial model computes every rank
component of the ordinary symmetric Jacquet derivative. -/
theorem ordinary_specialAt (j : ℕ) (z : MvPolynomial (𝒟).Segment.{max v w,v} ℤ) :
    ordinaryDerivative (E := E) σ τ hd j (specialAt 𝒟 (d+j+d) z) =
      specialAt 𝒟 j (baseDerivation Δ.base (endDerivation Δ.last z)) := by
  obtain ⟨ψ⟩ := HarmonicAnalysis.nonempty_unitaryAdditiveCharacter E.Carrier
  let hx := binaryProductExactness.{v,w} E 𝒟
  let hl := gradedInductionRingLaws E 𝒟 hx
  rw [← polynomialStep_apply]
  refine (gradedOrdinary_iff σ τ hd Δ z).mp ?_ j
  rw [gradedOrdinary_eq_pairedLoss σ hσ hc τ ha hi hd he ψ hx hl]
  exact pairedLoss_special E 𝒟 ψ hx hl Δ z

set_option maxHeartbeats 800000 in
include hσ hc ha hi he in
/-- Replace each distinguished copy by its interior, with every remaining
factor avoiding the same two endpoints. -/
theorem headProduct_expansion (hl : 1 < Δ.length) (a : (𝒟).Multisegment.{max v w,v}) (k : ℕ)
    (hm : ∀ Γ ∈ a, Γ.last ≠ Δ.last ∧ Γ.base ≠ Δ.base)
    (B : (𝒟).SegmentProductDatum.{max v w,v} n) (hb : B.HasSegmentHeads)
    (C : (𝒟).SegmentProductDatum.{max v w,v} m) (ht : C.HasSegmentHeads)
    (hs : B.multisegment = a + k • ({Δ} : (𝒟).Multisegment.{max v w,v}))
    (hr : C.multisegment = a + k • interiorOf Δ hl) :
    EndpointExpansion (E := E) (n := n) (m := m) σ τ hd k
      (headProductClass.{v,w} B hb) (headProductClass.{v,w} C ht) := by
  have hrank : Δ.rank = d := he.2.some.rank
  unfold headProductClass
  refine expansion_of_segment_products.{u,v,w,r} (E := E) (n := n) (m := m)
    σ τ hd Δ hl hrank a k hm B hb C ht
    (headProduct_length.{v,w} B hb) (headProduct_length.{v,w} C ht) hs hr ?_
  exact ordinary_specialAt.{u,v,w,r} σ hσ hc τ ha hi hd he

end Langlands.Endoscopy.ECR.SymmetricBlocks
