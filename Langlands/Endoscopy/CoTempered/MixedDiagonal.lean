import Langlands.Endoscopy.CoTempered.MixedProduct
import Langlands.Representation.Classification.HigherSpehElimination
import Langlands.Representation.Classification.SegmentHeadReplacementDatum
import Langlands.Representation.Classification.SegmentBaseShift

/-! # The diagonal of a single Speh block of Arthur length two -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex.Diagonal
open Langlands.Classification Langlands.Classification.SegmentCenter PadicField.TopologicalData
universe u v
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData}
    (Γ : D.Segment.{max u v,u})

/-- The union starts at the lower half-twist and has one extra entry. -/
def wide : D.Segment.{max u v,u} :=
  ⟨Γ.base.twist (-(1/2)), Γ.length + 1, Nat.succ_pos _⟩

/-- The intersection starts at the upper half-twist. A segment of length
one has no intersection term. -/
def narrow : Option (D.Segment.{max u v,u}) :=
  if h : 1 < Γ.length then some ⟨Γ.base.twist (1/2), Γ.length - 1, by omega⟩ else none

theorem precedes : (Γ.twist (-(1/2))).Precedes (Γ.twist (1/2)) := by
  have he : Γ.twist (1/2) = (Γ.twist (-(1/2))).twist 1 := by
    rw [Segment.twist_twist]
    norm_num
  rw [he]
  exact ⟨segment_isLinked_twist_one E D _, 1, by decide, by simp [Segment.twist]⟩

private theorem shifted (i : ℕ) :
    (Γ.twist (1/2)).member i = (Γ.twist (-(1/2))).member (i+1) := by
  simp only [Segment.member, Segment.twist, CuspidalDatum.twist_twist]
  congr 1
  push_cast
  ring

/-- The two half-twists have exactly the displayed union and intersection. -/
theorem replacement : (Γ.twist (-(1/2))).IsUnionIntersectionReplacement
    (Γ.twist (1/2)) (wide Γ) (narrow Γ) := by
  have hp := Γ.length_pos
  have common (i j : ℕ) (h : (Γ.twist (-(1/2))).member i = (Γ.twist (1/2)).member j) :
      i = j+1 := segment_member_injective E D _ (h.trans (shifted Γ j))
  constructor
  · ext ρ
    constructor
    · rintro ⟨i,hi,rfl⟩
      change i < Γ.length + 1 at hi
      cases i with
      | zero => exact Or.inl ⟨0,hp,rfl⟩
      | succ j => exact Or.inr ⟨j,Nat.lt_of_succ_lt_succ hi,shifted Γ j⟩
    · rintro (⟨i,hi,rfl⟩ | ⟨i,hi,rfl⟩)
      · exact ⟨i,Nat.lt_succ_of_lt hi,rfl⟩
      · exact ⟨i+1,Nat.succ_lt_succ hi,(shifted Γ i).symm⟩
  · by_cases h : 1 < Γ.length
    · simp only [narrow, dite_eq_left h]
      ext ρ
      constructor
      · rintro ⟨i,hi,rfl⟩
        change i < Γ.length - 1 at hi
        exact ⟨⟨i+1,by change i+1 < Γ.length; omega,(shifted Γ i).symm⟩,
          ⟨i,by change i < Γ.length; omega,rfl⟩⟩
      · rintro ⟨⟨i,hi,hρ⟩,⟨j,_,rfl⟩⟩
        have := common i j hρ
        change i < Γ.length at hi
        exact ⟨j,by change j < Γ.length - 1; omega,rfl⟩
    · simp only [narrow, dite_eq_right h]
      apply Set.eq_empty_of_forall_notMem
      rintro ρ ⟨⟨i,hi,hρ⟩,⟨j,_,rfl⟩⟩
      have := common i j hρ
      change i < Γ.length at hi
      omega

theorem centers (hc : HasCenter Γ 0) :
    ∀ B ∈ wide Γ :: (narrow Γ).toList, HasCenter B 0 := by
  intro B hB
  rcases List.mem_cons.mp hB with rfl | hB
  · unfold HasCenter at hc ⊢
    simp only [wide, CuspidalDatum.twist_twist, Nat.cast_add, Nat.cast_one]
    convert hc using 3; ring
  · unfold narrow at hB
    split at hB
    next h =>
      simp only [Option.toList_some, List.mem_singleton] at hB
      subst B
      unfold HasCenter at hc ⊢
      simp only [CuspidalDatum.twist_twist, Nat.cast_sub h.le, Nat.cast_one]
      convert hc using 3; ring
    next => simp at hB

private theorem degree : ((wide Γ :: (narrow Γ).toList).map Segment.degree).sum =
    2 * Γ.degree := by
  rw [List.map_cons,List.sum_cons,(replacement Γ).degree_sum
    (cuspidalIntegralTwistFreeness E D) (precedes Γ), two_mul]
  rfl

/-- The product of actual segment heads in the diagonal restriction. -/
def datum : D.SegmentProductDatum.{max u v,u} (2 * Γ.degree) :=
  (segmentHeadDatumOfList D _ (degree Γ)).val

theorem heads : (datum Γ).HasSegmentHeads := (segmentHeadDatumOfList D _ (degree Γ)).property.1

theorem label : (datum Γ).multisegment =
    (↑(wide Γ :: (narrow Γ).toList) : D.Multisegment.{max u v,u}) := by
  unfold SegmentProductDatum.multisegment datum
  rw [(segmentHeadDatumOfList D _ (degree Γ)).property.2]

theorem centered (hc : HasCenter Γ 0) : ∀ B ∈ (datum Γ).multisegment, HasCenter B 0 := by
  rw [label]
  exact fun B hB => centers Γ hc B (Multiset.mem_coe.mp hB)

variable (γ : letI := D.topology
    SmoothRep.{0,u,max u v} ℂ (GeneralLinear Γ.degree E.Carrier))
    {Z : letI := D.topology
    SmoothRep.{0,u,max u v} ℂ (GeneralLinear (2 * Γ.degree) E.Carrier)}

/-- The actual ordered induction of the two half-twists of `γ`. -/
abbrev pair : D.SegmentProductDatum.{max u v,u} (2 * Γ.degree) :=
  centeredSegmentHeadDatum.{u,v} E D Γ 2 γ

private theorem first : (pair Γ γ).segments ⟨0,by change 0 < 2; decide⟩ = Γ.twist (1/2) := by
  simp only [pair,centeredSegmentHeadDatum]
  norm_num

private theorem second : (pair Γ γ).segments ⟨1,by change 1 < 2; decide⟩ = Γ.twist (-(1/2)) := by
  simp only [pair,centeredSegmentHeadDatum]
  norm_num

/-- The Speh head is also the head of this specific ordered model. -/
theorem head (hγ : D.IsSegmentHead Γ γ)
    (hZ : (spehSegmentMultisegment Γ 2).IsLanglandsHead Z) : (pair Γ γ).IsLanglandsHead Z := by
  let := D.topology
  have ho : (pair Γ γ).IsPrecedenceOrdered := by
    intro i j hij h
    have h0 : i = ⟨0,by change 0 < 2; decide⟩ := by
      have hle : j.val < 2 := j.isLt
      exact Fin.ext (by change i.val = 0; omega)
    have h1 : j = ⟨1,by change 1 < 2; decide⟩ := by
      have hle : j.val < 2 := j.isLt
      exact Fin.ext (by change j.val = 1; omega)
    rw [h0,h1,first,second] at h
    exact (precedes Γ).not_reverse (cuspidalIntegralTwistFreeness E D) h
  have hh := centeredSegmentHeadDatum_hasSegmentHeads E D Γ 2 γ hγ
  obtain ⟨d,hd,ho',hh',hz⟩ := hZ
  obtain ⟨iso⟩ := orderedSegmentHeadProductIndependence.{u,v} E D _ d (pair Γ γ) ho' ho hh' hh hd
  exact ⟨ho,hh,hz.of_equiv (SmoothRep.equivOfIso iso)⟩

/-- The nonsplit sequence for the single mixed block with the supplied projection. -/
theorem original (hγ : D.IsSegmentHead Γ γ)
    (hZ : (spehSegmentMultisegment Γ 2).IsLanglandsHead Z) :
    letI := D.topology
    ∀ q : (pair Γ γ).induced.representation.IntertwiningMap Z.representation,
      Function.Surjective q →
      ∃ s : Original.{u,v} D (2 * Γ.degree) (datum Γ).induced (pair Γ γ).induced Z, s.q = q := by
  let := D.topology
  intro q hq
  obtain ⟨s,hq',hx,hz,hy⟩ := InputSequence.linked.{u,v} (D := D) (n := 2 * Γ.degree) (Z := Z)
    (pair Γ γ) (datum Γ) rfl
    (by rw [first Γ γ,second Γ γ]; exact precedes Γ) (wide Γ) (narrow Γ)
    (by rw [first Γ γ,second Γ γ]; exact (replacement Γ).symm) (label Γ) (heads Γ) (head Γ γ hγ hZ) q hq
  exact ⟨⟨s,hx,hz,hy⟩,hq'⟩

/-- The same sequence with the remaining tempered factor adjoined. -/
def family (hc : HasCenter Γ 0) (hγ : D.IsSegmentHead Γ γ)
    (hZ : (spehSegmentMultisegment Γ 2).IsLanglandsHead Z)
    {a : ℕ} (ha : 0 < a) {A : D.Multisegment.{max u v,u}}
    {P : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear a E.Carrier)}
    (hP : A.IsLanglandsHead P) (hA : ∀ B ∈ A, HasCenter B 0)
    (s : Original.{u,v} D (2 * Γ.degree) (datum Γ).induced (pair Γ γ).induced Z) :
    letI := D.topology
    let Φ := D.binaryNormalizedProductFunctor.{u,max u v} a (2 * Γ.degree)
    Original.{u,v} D (a + 2 * Γ.degree) (Φ.obj (P,(datum Γ).induced))
      (Φ.obj (P,(pair Γ γ).induced)) (Φ.obj (P,Z)) :=
  Original.withTempered ha (Nat.mul_pos (by decide) Γ.degree_pos) hP hA hc (pair Γ γ) (datum Γ)
    rfl (head Γ γ hγ hZ) (heads Γ) (centered Γ hc) s.toInputSequence

end Langlands.Endoscopy.TwistedAubert.GLComplex.Diagonal
