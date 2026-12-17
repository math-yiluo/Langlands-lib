import Langlands.Endoscopy.ECR.SegmentEvaluation
import Langlands.Endoscopy.ECR.SegmentSecond

/-! # Symmetric Jacquet projection on the segment polynomial generators -/

noncomputable section
namespace Langlands.Endoscopy.ECR.SymmetricBlocks
open Aubert Aubert.SegmentEndDerivation EndpointProduct MvPolynomial DirectSum
open PadicField.TopologicalData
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

theorem specialAt_X (Γ : (𝒟).Segment.{max v w,v}) (n : ℕ) :
    specialAt 𝒟 n (X Γ) = component ℤ ℕ (Classes.{v,max v w} E) n
      (gradedInclusion E 𝒟 Γ.degree (segmentSpecialClass E 𝒟 Γ)) := by
  let hx := binaryProductExactness.{v,w} E 𝒟
  let hl := gradedInductionRingLaws E 𝒟 hx
  let := gradedInductionRing E 𝒟 hx hl
  have hX : segmentSpecialPolynomialEvaluation E 𝒟 hx hl (X Γ) = gradedSegmentSpecial E 𝒟 Γ :=
    MvPolynomial.eval₂Hom_X' _ _ _
  exact congrArg (component ℤ ℕ (Classes.{v,max v w} E) n) hX

theorem specialAt_X_ne (Γ : (𝒟).Segment.{max v w,v}) {n : ℕ} (hn : Γ.degree ≠ n) :
    specialAt 𝒟 n (X Γ) = 0 := by
  rw [specialAt_X,gradedInclusion,component.of,dite_eq_right hn]

theorem specialAt_one (n : ℕ) : specialAt.{v,w} 𝒟 n 1 =
    component ℤ ℕ (Classes.{v,max v w} E) n (gradedUnit E 𝒟) := by
  let hx := binaryProductExactness.{v,w} E 𝒟
  let hl := gradedInductionRingLaws E 𝒟 hx
  let := gradedInductionRing E 𝒟 hx hl
  exact congrArg (component ℤ ℕ (Classes.{v,max v w} E) n)
    (map_one (segmentSpecialPolynomialEvaluation E 𝒟 hx hl))

theorem SegmentModel.specialAt_eq {U : SmoothRep.{0,v,max v w} ℂ (GeneralLinear m E.Carrier)}
    (J : SegmentModel.{v,w} ({} : E.TopologicalData) U) :
    specialAt 𝒟 m (X J.seg) = ofRepresentation U J.finite := by
  obtain ⟨Γ,rfl,hq⟩ := J
  have hg := (Classification.segmentWeakQuotientHeadUpgrade E 𝒟
    (Classification.segmentSpecialConstituentExistence.{v,max v w} E 𝒟) Γ U).mp hq
  rw [specialAt_X,gradedInclusion,component.lof_self]
  exact segmentSpecialClass_of_object E 𝒟 Γ U _ hg

theorem SegmentInterior.specialAt_eq {Δ : (𝒟).Segment.{max v w,v}} (hl : 1 < Δ.length)
    (C : SegmentInterior.{v,w} Δ m) :
    specialAt 𝒟 m (EndpointProduct.factor Δ hl false false) = simpleClass C.value := by
  rw [EndpointProduct.factor,baseTail]
  rcases C.description with ⟨h,rfl,hc⟩ | ⟨J,h,hb⟩
  · rw [dite_eq_right (by simp [h]),specialAt_one,gradedUnit,gradedInclusion,component.lof_self]
    rw [show C.value = emptyMiddle.{v,w} E from hc]
    rfl
  · have hp := J.seg.length_pos
    have hgt : 1 < (Δ.dropLastNonempty hl).length := by simp; omega
    have he : dropBase (Δ.dropLastNonempty hl) hgt = J.seg := by
      refine segment_ext hb.symm ?_
      change Δ.length - 1 - 1 = J.seg.length
      omega
    rw [dite_eq_left hgt,he,J.specialAt_eq]
    rfl

theorem specialAt_factor_ne (Δ : (𝒟).Segment.{max v w,v}) (hl : 1 < Δ.length)
    (hr : Δ.rank = d) (hne : Δ.degree ≠ d+m+d) :
    specialAt 𝒟 m (EndpointProduct.factor Δ hl false false) = 0 := by
  have h := degree_interior Δ hl
  rw [hr] at h
  have hu : (interiorOf Δ hl).degree ≠ m := by omega
  rw [EndpointProduct.factor,baseTail]
  rw [interiorOf] at hu
  split_ifs at hu ⊢
  · exact specialAt_X_ne _ (by simpa [Multisegment.degree] using hu)
  · rw [specialAt_one,gradedUnit,gradedInclusion,component.of,
      dite_eq_right (by simpa [Multisegment.degree] using hu)]

private theorem same_of_ends {Γ Δ : (𝒟).Segment.{max v w,v}}
    (hl : Γ.last = Δ.last) (hb : Γ.base = Δ.base) : Γ = Δ := by
  have hmem : Δ.member (Γ.length-1) = Δ.member (Δ.length-1) := by
    simpa only [Segment.last,Segment.member,hb] using hl
  have he := Classification.segment_member_injective E 𝒟 Δ hmem
  have := Γ.length_pos
  have := Δ.length_pos
  exact segment_ext hb (by omega)

section
omit [TopologicalSpace E.Carrier] [ValuativeRel E.Carrier] [IsNonarchimedeanLocalField E.Carrier]
  [ValuativeExtension (Padic p) E.Carrier] [IsModuleTopology (Padic p) E.Carrier]

/-- The degree-lowering operator on polynomials for a fixed ordered pair of ends. -/
def polynomialStep {T : E.TopologicalData} (Δ : T.Segment.{w,v}) :
    Module.End ℤ (MvPolynomial T.Segment.{w,v} ℤ) :=
  (baseDerivation Δ.base).toLinearMap.comp (endDerivation Δ.last).toLinearMap

theorem polynomialStep_apply {T : E.TopologicalData} (Δ : T.Segment.{w,v})
    (x : MvPolynomial T.Segment.{w,v} ℤ) :
    polynomialStep Δ x = baseDerivation Δ.base (endDerivation Δ.last x) := rfl

/-- The two cross terms come from distinct factors. -/
theorem polynomialStep_mul {T : E.TopologicalData} (Δ : T.Segment.{w,v})
    (x y : MvPolynomial T.Segment.{w,v} ℤ) :
    polynomialStep Δ (x * y) = x * polynomialStep Δ y + y * polynomialStep Δ x +
      endDerivation Δ.last x * baseDerivation Δ.base y +
      baseDerivation Δ.base x * endDerivation Δ.last y := by
  simp only [polynomialStep_apply,Derivation.leibniz,smul_eq_mul,map_add]
  ring

end

theorem polynomial_of_ne {Γ Δ : (𝒟).Segment.{max v w,v}} (h : Γ ≠ Δ) :
    baseDerivation Δ.base (endDerivation Δ.last (X Γ)) = 0 := by
  by_cases he : Γ.last = Δ.last
  · have hb : Γ.base ≠ Δ.base := fun hb => h (same_of_ends he hb)
    rw [endDerivation_X_of_eq he,endTail]
    split
    · exact baseDerivation_X_of_ne hb
    · exact Derivation.map_one_eq_zero _
  · rw [endDerivation_X_of_ne he,map_zero]

variable {F : Type u} [Field F] [Algebra F E.Carrier] (σ : E.Carrier ≃ₐ[F] E.Carrier)
    (hσ : σ * σ = 1) (hc : Continuous σ)
    {R : Type r} [AddCommGroup R] [Module ℂ R] (τ : Representation ℂ (GeneralLinear d E.Carrier) R)
    (hs : IsSupercuspidal τ) (hi : τ.IsIrreducible) (hd : 0 < d)

theorem ordinary_specialAt_one (Δ : (𝒟).Segment.{max v w,v}) (j : ℕ) :
    ordinaryDerivative (E := E) σ τ hd j (specialAt 𝒟 (d+j+d) 1) =
      specialAt 𝒟 j (polynomialStep Δ 1) := by
  rw [specialAt_one,gradedUnit,gradedInclusion,component.of,dite_eq_right (by omega),map_zero,
    polynomialStep_apply,Derivation.map_one_eq_zero,map_zero,map_zero]

include hσ hc hs hi in
/-- The rankwise comparison for each single variable, including variables of
unrelated rank and the empty interior in rank zero. -/
theorem ordinary_specialAt_X (Δ : (𝒟).Segment.{max v w,v}) (hl : 1 < Δ.length)
    (hit : Endpoints (E := E) σ τ Δ) (Γ : (𝒟).Segment.{max v w,v}) (j : ℕ) :
    ordinaryDerivative (E := E) σ τ hd j (specialAt 𝒟 (d+j+d) (X Γ)) =
      specialAt 𝒟 j (polynomialStep Δ (X Γ)) := by
  rw [polynomialStep_apply]
  have he : baseDerivation Δ.base (endDerivation Δ.last (X Δ)) = EndpointProduct.factor Δ hl false false := by
    rw [endDerivation_X_of_eq rfl,endTail_of_one_lt hl,EndpointProduct.factor]
    exact baseDerivation_X _
  by_cases hg : Γ.degree = d+j+d
  · let U : SmoothRep.{0,v,max v w} ℂ (GeneralLinear (d+j+d) E.Carrier) :=
      hg ▸ segmentSpecialObject E 𝒟 Γ
    have hq : (𝒟).IsSegmentQuotient Γ (hg.symm ▸ U) := by
      have ht (n : ℕ) (h : Γ.degree = n) : (h.symm ▸
          (h ▸ segmentSpecialObject E 𝒟 Γ : SmoothRep.{0,v,max v w} ℂ (GeneralLinear n E.Carrier))) =
          segmentSpecialObject E 𝒟 Γ := by cases h; rfl
      unfold U
      rw [ht _ hg]
      exact (segmentSpecialObject_spec E 𝒟 Γ).isSegmentQuotient
    let J : SegmentModel.{v,w} ({} : E.TopologicalData) U := ⟨Γ,hg,hq⟩
    rw [show specialAt 𝒟 (d+j+d) (X Γ) = ofRepresentation U J.finite from J.specialAt_eq]
    by_cases h : Γ = Δ
    · subst Δ
      obtain ⟨C,hc'⟩ := J.ordinary_interior σ hσ hc τ hs hi hd hit
      rw [hc',he]
      exact (C.specialAt_eq hl).symm
    · have hm : ¬ Endpoints (E := E) σ τ J.seg := fun H => h (same_of_ends
        (H.1.some.datum_eq hit.1.some) (H.2.some.datum_eq hit.2.some))
      rw [J.ordinary_of_miss σ hσ hc τ hs hi hd hm,polynomial_of_ne h,map_zero]
  · rw [specialAt_X_ne Γ hg,map_zero]
    by_cases h : Γ = Δ
    · subst Γ
      rw [he,specialAt_factor_ne Δ hl hit.2.some.rank hg]
    · rw [polynomial_of_ne h,map_zero]

end Langlands.Endoscopy.ECR.SymmetricBlocks
