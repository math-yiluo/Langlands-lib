import Langlands.AllFieldBZ.Representation.Classification.SegmentSocleDerivativeConstituentSupport
import Langlands.AllFieldBZ.Representation.CuspidalSupport.BinaryProductSupport
import Langlands.AllFieldBZ.Representation.Derivative.LeibnizConstituentExtraction
import Langlands.Representation.Smooth.FiniteLengthGrothendieckIso

/-! Finite length and actual support witnesses for derivatives of segment products. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification.SegmentProductDerivativeConstituentSupport

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open SegmentProductOrderedAssembly SegmentSocleDerivativeConstituentSupport
open NonjuxtaposedSegmentSupport
open Langlands.Derivative
  (LeibnizIndex leibnizIndices_left_le leibnizIndices_right_le leibnizIndices_rank leibnizIndices_sum)
open Langlands.Derivative.ProductDerivativesFiniteLength (isFiniteLength_of_finiteDimensional)
open Langlands.SmoothRep (hasFiniteLength_of_iso hasFiniteLength_of_isIrreducible)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

private theorem finiteLength_of_rankCast {a b : ℕ} (h : a = b)
    (C : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier))
    (hC : letI := T.topology; ((generalLinearRankCast T h).obj C).HasFiniteLength) :
    letI := T.topology; C.HasFiniteLength := by
  subst h
  exact hC

private theorem segmentDerivative_hasFiniteLength
    (hSegment : SegmentSocleDerivativeStatement.{uF,uV})
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology)
    (Δ : Segment.{uV,uF} T)
    (A : letI := T.topology; SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
    (hA : T.IsSegmentSocle Δ A) (j : ℕ) (hj : j ≤ Δ.degree) :
    letI := T.topology; ((generalLinearDerivative T ψ Δ.degree j hj).obj A).HasFiniteLength := by
  let _ := T.topology
  by_cases hz : j = 0
  · subst j
    exact hasFiniteLength_of_isIrreducible hA.choose_spec.2.1
  have hS := hSegment F T ψ Δ A hA
  by_cases hr : j = Δ.rank
  · subst j
    let D := (generalLinearDerivative T ψ Δ.degree Δ.rank hj).obj A
    by_cases h₂ : 2 ≤ Δ.length
    · let Γ : Segment.{uV,uF} T := ⟨Δ.base, Δ.length - 1, by omega⟩
      have hdeg : Δ.degree - Δ.rank = Γ.degree := by
        simpa only [Segment.degree, Γ, Nat.one_mul] using (Nat.sub_mul Δ.length 1 Δ.rank).symm
      have hD := hS.2.2 hj h₂ hdeg
      exact finiteLength_of_rankCast T hdeg D (hasFiniteLength_of_isIrreducible hD.choose_spec.2.1)
    · have h₁ : Δ.length = 1 := by have := Δ.length_pos; omega
      let : Module.Finite ℂ D := Module.finite_of_finrank_eq_succ (hS.2.1 hj h₁)
      exact isFiniteLength_of_finiteDimensional D.representation
  · let D := (generalLinearDerivative T ψ Δ.degree j hj).obj A
    let : Subsingleton D := hS.1 j hj (by omega) hr
    exact isFiniteLength_of_finiteDimensional D.representation

private theorem rankCast_factors {a b c : ℕ} (h : a + b = c) :
    letI := T.topology
    ∀ (A : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier))
      (B : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier))
      (D : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear c F.Carrier)),
      A.HasFiniteLength → B.HasFiniteLength → D.IsIrreducible →
      SmoothRep.IsSubquotient D ((generalLinearRankCast T h).obj
        ((T.binaryNormalizedProductFunctor a b).obj (A, B))) →
      ∃ (E : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier))
        (H : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier)),
        E.IsIrreducible ∧ SmoothRep.IsSubquotient E A ∧
        H.IsIrreducible ∧ SmoothRep.IsSubquotient H B ∧
        SmoothRep.IsSubquotient D ((generalLinearRankCast T h).obj
          ((T.binaryNormalizedProductFunctor a b).obj (E, H))) := by
  cases h
  intro A B D hA hB hD hOcc
  exact exists_irreducible_factor_subquotients_of_binaryProduct T A B hA hB D hD hOcc

private theorem rankCast_support {a b c : ℕ} (h : a + b = c) :
    letI := T.topology
    ∀ (A : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear a F.Carrier))
      (B : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear b F.Carrier))
      (D : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear c F.Carrier))
      (s t : Multiset (CuspidalDatum.{uV,uF} T)),
      T.IsSupercuspidalSupport A s → T.IsSupercuspidalSupport B t → D.IsIrreducible →
      SmoothRep.IsSubquotient D ((generalLinearRankCast T h).obj
        ((T.binaryNormalizedProductFunctor a b).obj (A, B))) → T.IsSupercuspidalSupport D (s + t) := by
  cases h
  intro A B D s t hA hB hD hOcc
  exact CuspidalSupport.binaryProductConstituentSupport T hA hB hD hOcc

/-- The derivative of an actual supplied segment product has finite length.
Every constituent has a support selected by shortening some positions, and
the ranks of those positions add up to the given derivative order. -/
theorem product_support_and_finiteLength
    (hSegment : SegmentSocleDerivativeStatement.{uF,uV})
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology) (l : ℕ) :
    letI := T.topology
    ∀ {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n), d.length = l → d.HasSegmentSocles →
    ∀ (j : ℕ) (hj : j ≤ n),
      ((generalLinearDerivative T ψ n j hj).obj d.induced).HasFiniteLength ∧
      ∀ D : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (n - j) F.Carrier),
        D.IsIrreducible →
        SmoothRep.IsSubquotient D ((generalLinearDerivative T ψ n j hj).obj d.induced) →
        ∃ bs : Fin d.length → Bool,
          j = (∑ i, if bs i then (d.segments i).rank else 0) ∧
          T.IsSupercuspidalSupport D (content d.segments bs) := by
  let _ := T.topology
  induction l with
  | zero =>
    intro n d hlen hd j hj
    have hn : n = 0 := by simpa [hlen] using d.degree_sum.symm
    subst n
    have hz : j = 0 := by omega
    subst j
    have hline := finrank_zeroDatum d
    let : Module.Finite ℂ d.induced := Module.finite_of_finrank_eq_succ hline
    refine ⟨isFiniteLength_of_finiteDimensional d.induced.representation, ?_⟩
    intro D hD _
    exact ⟨fun _ => false, by simp, by simpa [content, hlen] using support_zero T D hD⟩
  | succ l ih =>
    intro n d hlen hd j hj
    rcases d with ⟨r, segments, hsum, blocks⟩
    dsimp at hlen
    subst r
    rw [Fin.sum_univ_succ] at hsum
    cases hsum
    let td : SegmentProductDatum.{uV,uF} T (∑ i : Fin l, (segments i.succ).degree) :=
      ⟨l, Fin.tail segments, rfl, fun i => blocks i.succ⟩
    let Δ := segments 0
    let A := blocks 0
    rw [← datum_cons T segments blocks]
    have hDΔ : T.IsSegmentSocle Δ A := hd 0
    have hDtd : td.HasSegmentSocles := fun i => hd i.succ
    have hA (p : ℕ) (hp : p ≤ Δ.degree) :=
      segmentDerivative_hasFiniteLength T hSegment ψ Δ A hDΔ p hp
    have hB (q : ℕ) (hq : q ≤ ∑ i : Fin l, (segments i.succ).degree) :=
      (ih td rfl hDtd q hq).1
    obtain ⟨e⟩ := nonempty_cons_iso_binary Δ A td
    let J := generalLinearDerivative T ψ _ j hj
    have hProduct := binaryProductDerivative_hasFiniteLength T ψ hj A td.induced hA hB
    refine ⟨hasFiniteLength_of_iso (J.mapIso e.symm) hProduct, ?_⟩
    intro D hD hOcc
    obtain ⟨x, hx⟩ := exists_leibnizSmoothPiece_subquotient T ψ hj A td.induced D hD
      (hOcc.of_iso_right (J.mapIso e))
    let p := x.val.1
    let q := x.val.2
    have hp := leibnizIndices_left_le x.property
    have hq := leibnizIndices_right_le x.property
    have hr := leibnizIndices_rank x.property
    obtain ⟨E, H, hE, hE', hH, hH', hP⟩ := rankCast_factors T hr _ _ D (hA p hp) (hB q hq) hD hx
    obtain ⟨b, hb, hsE⟩ := segment_support T hSegment ψ Δ A hDΔ p hp E hE hE'
    obtain ⟨bs, hbs, hsH⟩ := (ih td rfl hDtd q hq).2 H hH hH'
    have hs := rankCast_support T hr E H D _ _ hsE hsH hD hP
    let segs : Fin (l + 1) → Segment.{uV,uF} T := Fin.cons Δ (fun i => td.segments i)
    let flags : Fin (l + 1) → Bool := Fin.cons b (fun i => bs i)
    refine ⟨flags, ?_, ?_⟩
    · change j = (∑ i : Fin (l + 1), if flags i then (segs i).rank else 0)
      rw [Fin.sum_univ_succ]
      change j = (if b then Δ.rank else 0) + ∑ i, if bs i then (td.segments i).rank else 0
      rw [← hb, ← hbs]
      exact (leibnizIndices_sum x.property).symm
    · change T.IsSupercuspidalSupport D (∑ i : Fin (l + 1), residualContent (segs i) (flags i))
      rw [Fin.sum_univ_succ]
      exact hs

end Langlands.AllFieldBZ.Classification.SegmentProductDerivativeConstituentSupport
