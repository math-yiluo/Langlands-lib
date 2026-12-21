import Langlands.Endoscopy.CoTempered.MixedDualAt
import Langlands.Representation.Aubert.InvolutivityProof
import Langlands.Representation.Aubert.SegmentSocleHeadProof

/-! # Ordinary terminal comparisons for irreducibles and segments -/

noncomputable section
namespace Langlands.Endoscopy.TwistedAubert.GLComplex
open GeneralLinear SmoothRep CuspidalSupport Aubert Aubert.ActualCutComplex Classification
open _root_.CategoryTheory
universe u v
set_option maxHeartbeats 1000000

variable {p : ℕ} [Fact p.Prime] {E : PadicField.{u} p} {D : E.TopologicalData} {n k l : ℕ}
    {X Y : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier)}

namespace SupportAt

theorem ofSubquotient (s : SupportAt.{u,v} D Y k)
    (h : letI := D.topology; SmoothRep.IsSubquotient X Y) : SupportAt.{u,v} D X k := by
  let := D.topology
  obtain ⟨B,σ,hσ,hqc,hs,hk⟩ := s
  exact ⟨B,σ,hσ,hqc,SegmentHeadSupport.isSubquotient_trans h hs,hk⟩

/-- The support controls the actual complex of the underlying representation,
including factors that have no twist. -/
theorem concentrated (s : SupportAt.{u,v} D X k) (hn : 0 < n)
    (hX : letI := D.topology; X.HasFiniteLength) :
    k + 1 ≤ n ∧ ConcentratedAt.{u,v} E D X k := by
  let := D.topology
  obtain ⟨B,σ,hσ,hqc,hsub,rfl⟩ := s
  have hpos := length_pos_of_pos B hn
  refine ⟨by have := B.length_le; omega, ?_⟩
  have hbound := quasicuspidal_subquotient_hasJacquetBlockBound.{u,v} E D B σ hqc X hsub
  refine concentratedAt_of_associatedJacquet.{u,v} E D B hn σ hσ hqc X hX hsub _
    (jacquetConcentratedAt_of_upperSingletonGraded.{u,v} D
      (LevisAssociated (F := E.Carrier) B) X _ ?_ ?_)
  · intro C hBC
    have hlen := hBC.length_eq
    have hC : HasJacquetBlockBound.{u,v} E D C X := by
      intro J hJ
      apply hbound J
      rwa [hlen]
    rw [hlen]
    intro S w hS hL hw
    exact ⟨fun hm => bundledSupportQuotient_injective_before_target.{u,v}
      D X C S w hw hC hS hL hm,
      fun j hj => bundledSupportQuotient_exact_below_target.{u,v}
        D X C S w hw hC hS hL j hj⟩
  · intro j hj C _
    apply (jacquetDegree_subsingleton_iff.{u,max u v} D C X.representation j).mp
    exact jacquet_degree_subsingleton_of_aboveSupport.{u,v} E D B C X
      (degreesVanishAboveSupport_of_jacquetBlockBound.{u,v} E D B hn X hbound) j hj

/-- An irreducible target can be detected by the unsigned choice of class. -/
theorem dualAt_iff (s : SupportAt.{u,v} D X k) (hn : 0 < n)
    (hX : letI := D.topology; X.HasFiniteLength)
    (hY : letI := D.topology; Y.IsIrreducible) : letI := D.topology
    let x := GeneralLinear.finiteLengthClass n E.Carrier X hX
    let y := GeneralLinear.finiteLengthClass n E.Carrier Y (hasFiniteLength_of_isIrreducible hY)
    DualAt.{u,v} D X Y k ↔
      alternatingOperator.{u,v} E D n x = y ∨ alternatingOperator.{u,v} E D n x = -y := by
  let := D.topology
  obtain ⟨hk,he⟩ := s.concentrated hn hX
  have hc := signed_alternating_terminal_class.{u,v} E D k hk X hX he
  let Z := terminalObject.{u,v} E D X hX k
  have ht := hasFiniteLength_of_isIrreducible hY
  constructor
  · rintro ⟨_,⟨e⟩⟩
    have h := hc.trans (FiniteLengthGrothendieckGroup.ofRepresentation_eq_of_equiv
      Z.property ht e)
    rcases neg_one_pow_eq_or ℤ (n - (k + 1)) with hs | hs
    · rw [hs,one_smul] at h
      exact Or.inl h
    · rw [hs,neg_smul,one_smul,neg_eq_iff_eq_neg] at h
      exact Or.inr h
  · intro h
    have hne := ofRepresentation_ne_neg_irreducible Z.val Y Z.property hY ht
    refine ⟨hX,(ofRepresentation_eq_irreducible_iff Z.val Y Z.property hY ht).mp ?_⟩
    have hc' := hc.symm
    rcases h with h | h <;> rw [h] at hc' <;>
      rcases neg_one_pow_eq_or ℤ (n - (k + 1)) with hs | hs <;>
      simp only [hs,one_smul,neg_smul,neg_neg] at hc'
    · exact hc'
    · exact (hne hc').elim
    · exact (hne hc').elim
    · exact hc'

end SupportAt

/-- Reverse an ordinary comparison between two irreducibles at the support
degree of the second one. -/
theorem DualAt.reverse (h : DualAt.{u,v} D X Y k) (hn : 0 < n)
    (sX : SupportAt.{u,v} D X k) (sY : SupportAt.{u,v} D Y l)
    (hX : letI := D.topology; X.IsIrreducible) (hY : letI := D.topology; Y.IsIrreducible) :
    DualAt.{u,v} D Y X l := by
  let := D.topology
  have fX := hasFiniteLength_of_isIrreducible hX
  have fY := hasFiniteLength_of_isIrreducible hY
  have hi := LinearMap.congr_fun (involutivity.{u,v} E D n)
    (GeneralLinear.finiteLengthClass n E.Carrier X fX)
  let x := GeneralLinear.finiteLengthClass n E.Carrier X fX
  change alternatingOperator.{u,v} E D n (alternatingOperator.{u,v} E D n x) = x at hi
  apply (sY.dualAt_iff hn fY hX).mpr
  rcases (sX.dualAt_iff hn fX hY).mp h with he | he
  · rw [he] at hi
    exact Or.inl hi
  · rw [he,map_neg,neg_eq_iff_eq_neg] at hi
    exact Or.inr hi

/-- A pair of ordinary terminal models with support witnesses in both
directions. The two degrees can be specified independently. -/
structure DualPair (D : E.TopologicalData) {n : ℕ}
    (X Y : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear n E.Carrier))
    (k l : ℕ) : Prop where
  source : SupportAt.{u,v} D X k
  target : SupportAt.{u,v} D Y l
  forward : DualAt.{u,v} D X Y k
  backward : DualAt.{u,v} D Y X l

theorem DualPair.ofIrreducible (h : DualAt.{u,v} D X Y k) (hn : 0 < n)
    (sX : SupportAt.{u,v} D X k) (sY : SupportAt.{u,v} D Y l)
    (hX : letI := D.topology; X.IsIrreducible) (hY : letI := D.topology; Y.IsIrreducible) :
    DualPair.{u,v} D X Y k l :=
  ⟨sX,sY,h,h.reverse hn sX sY hX hY⟩

theorem DualPair.symm (h : DualPair.{u,v} D X Y k l) : DualPair.{u,v} D Y X l k :=
  ⟨h.target,h.source,h.backward,h.forward⟩

section Segment
variable (Δ : D.Segment.{max u v,u})
    {A B : letI := D.topology; SmoothRep.{0,u,max u v} ℂ (GeneralLinear Δ.degree E.Carrier)}

theorem SupportAt.socle (h : D.IsSegmentSocle Δ A) :
    SupportAt.{u,v} D A (Δ.length - 1) := by
  let := D.topology
  obtain ⟨P,_,_,j,hj⟩ := h.isSegmentSubrepresentation
  have hc := segmentFactors_isIrreducible_isLeviCuspidal E D Δ.length Δ.length_pos Δ.rank_pos P
  exact ⟨BlockShape.uniform Δ.length Δ.rank Δ.rank_pos,
    FiniteTensor.externalSmoothObject (D.segmentFactors P.obj Δ.length Δ.rank_pos),
    hasFiniteLength_of_isIrreducible hc.1,hc.2.2,
    SmoothRep.isSubquotient_iff_exists.mpr ⟨A,SmoothRep.ofHom j,𝟙 _,hj,Function.surjective_id⟩,rfl⟩

theorem SupportAt.head (h : D.IsSegmentHead Δ B) :
    SupportAt.{u,v} D B (Δ.length - 1) := by
  let := D.topology
  obtain ⟨P,_,_,q,hq⟩ := h.isSegmentQuotient
  have hc := segmentFactors_isIrreducible_isLeviCuspidal E D Δ.length Δ.length_pos Δ.rank_pos P
  exact ⟨BlockShape.uniform Δ.length Δ.rank Δ.rank_pos,
    FiniteTensor.externalSmoothObject (D.segmentFactors P.obj Δ.length Δ.rank_pos),
    hasFiniteLength_of_isIrreducible hc.1,hc.2.2,
    SmoothRep.IsQuotient.isSubquotient ⟨SmoothRep.ofHom q,hq⟩,rfl⟩

/-- The actual terminal quotients exchange the strong socle and head of an
increasing segment induction. -/
theorem DualPair.segment (ha : D.IsSegmentSocle Δ A) (hb : D.IsSegmentHead Δ B) :
    DualPair.{u,v} D A B (Δ.length - 1) (Δ.length - 1) := by
  let := D.topology
  obtain ⟨_,_,hA,_⟩ := ha.isSegmentSubrepresentation
  obtain ⟨_,_,hB,_⟩ := hb.isSegmentQuotient
  have sA := SupportAt.socle Δ ha
  have h : DualAt.{u,v} D A B (Δ.length - 1) := by
    apply (sA.dualAt_iff Δ.degree_pos (hasFiniteLength_of_isIrreducible hA) hB).mpr
    have he := segmentSocleHead.{u,v} E D Δ A B ha hb
    dsimp only at he
    rcases neg_one_pow_eq_or ℤ (Δ.degree - Δ.length) with hs | hs
    · rw [hs,one_smul] at he
      exact Or.inl he
    · rw [hs,neg_one_smul] at he
      exact Or.inr he
  exact .ofIrreducible h Δ.degree_pos sA (SupportAt.head Δ hb) hA hB

end Segment
end Langlands.Endoscopy.TwistedAubert.GLComplex
