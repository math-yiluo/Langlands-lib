import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadDerivativeSupport

/-! Supports of derivatives of products of special heads. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open CategoryTheory

namespace Langlands.AllFieldBZ.Classification.HeadDerivative

open Langlands.GeneralLinear LocalFieldPackage.TopologicalData Langlands.AllFieldBZ.Derivative
open SegmentProductOrderedAssembly SegmentSocleDerivativeConstituentSupport
open Langlands.Derivative
  (leibnizIndices_left_le leibnizIndices_right_le leibnizIndices_rank)
open Langlands.Derivative.ProductDerivativesFiniteLength (isFiniteLength_of_finiteDimensional)
open Langlands.SmoothRep (hasFiniteLength_of_iso)

universe uF uV

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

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

/-- The support of each simple constituent of a product derivative is a
union of terminal truncations of the original segments. -/
theorem product
    (ψ : @HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier _ T.topology) (l : ℕ) :
    letI := T.topology
    ∀ {n : ℕ} (d : SegmentProductDatum.{uV,uF} T n), d.length = l →
    (∀ i, T.IsSegmentHead (d.segments i) (d.blocks i)) →
    ∀ (j : ℕ) (hj : j ≤ n),
      ((generalLinearDerivative T ψ n j hj).obj d.induced).HasFiniteLength ∧
      ∀ D : SmoothRep.{0,uF,max uF uV} ℂ (GeneralLinear (n - j) F.Carrier),
        D.IsIrreducible →
        SmoothRep.IsSubquotient D ((generalLinearDerivative T ψ n j hj).obj d.induced) →
        ∃ (s : Multiset (CuspidalDatum.{uV,uF} T)) (A : Fin d.length → Option (Segment.{uV,uF} T)),
          T.IsSupercuspidalSupport D s ∧ (∀ i, Segment.IsTerminalTruncation (A i) (d.segments i)) ∧
          {ρ | ρ ∈ s} = ⋃ i, Segment.optionalSupport (A i) := by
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
    exact ⟨0, fun _ => none, support_zero T D hD, fun _ => trivial, by simp [Segment.optionalSupport]⟩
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
    have hDΔ : T.IsSegmentHead Δ A := hd 0
    have hDtd : ∀ i, T.IsSegmentHead (td.segments i) (td.blocks i) := fun i => hd i.succ
    have hA (p : ℕ) (hp : p ≤ Δ.degree) :=
      (single T ψ Δ A hDΔ p hp).1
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
    obtain ⟨s, b, hsE, hb, he⟩ := (single T ψ Δ A hDΔ p hp).2 E hE hE'
    obtain ⟨t, bs, hsH, hbs, he'⟩ := (ih td rfl hDtd q hq).2 H hH hH'
    have hs := rankCast_support T hr E H D _ _ hsE hsH hD hP
    let flags : Fin (l + 1) → Option (Segment.{uV,uF} T) := Fin.cons b (fun i => bs i)
    refine ⟨s + t, flags, hs, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hb
      · exact hbs j
    · change {ρ | ρ ∈ s + t} = ⋃ i : Fin (l + 1), Segment.optionalSupport (flags i)
      have hset : {ρ | ρ ∈ s + t} = {ρ | ρ ∈ s} ∪ {ρ | ρ ∈ t} := by ext; simp
      rw [hset, he, he']
      ext ρ
      simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ, flags,
        Fin.cons_zero, Fin.cons_succ]
      rfl

end Langlands.AllFieldBZ.Classification.HeadDerivative
