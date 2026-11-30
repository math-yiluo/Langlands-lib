import Langlands.AllFieldBZ.Representation.Classification.SegmentOppositeEndpointsStatement
import Langlands.AllFieldBZ.Representation.Classification.SegmentHeadExistenceProof
import Langlands.AllFieldBZ.Representation.Induction.ProductDualReversalProof
import Langlands.Representation.Classification.ConstituentAutomorphismTransport
import Langlands.Representation.Classification.HeadTargetTransport
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle

/-! Opposite segment descriptions via normalized product reversal and duality. -/

noncomputable section

namespace Langlands.AllFieldBZ.Classification

open CategoryTheory Langlands.GeneralLinear LocalFieldPackage.TopologicalData
open Langlands.Classification (IsIrreducibleSocle IsIrreducibleHead HasIrreducibleSocle)
open Langlands.AllFieldBZ.Parabolic (productDualReversal nonempty_inverseTranspose_contragredient)

universe uF uV uG

variable {F : LocalFieldPackage.{uF}} (T : F.TopologicalData)

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency.types false in
private theorem head_of_socle_reversed {n : ℕ} (hn : 0 < n) (B : BlockShape n) :
    letI := T.topology
    ∀ (A : ∀ i, SmoothRep.{0, uF, uV} ℂ (GeneralLinear (B.size i) F.Carrier)),
      (∀ i, (A i).IsIrreducible) →
      ∀ P : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier),
        IsIrreducibleSocle ((T.normalizedProductInductionFunctor B).obj A).representation
          P.representation →
        IsIrreducibleHead
          ((T.normalizedProductInductionFunctor B.reverse).obj
            (fun i => A i.rev)).representation P.representation := by
  let := T.topology
  intro A hA P hP
  let := T.generalLinearTopologicalGroup n
  let Q := (T.normalizedProductInductionFunctor B.reverse).obj (fun i => A i.rev)
  let θ := inverseTranspose n F.Carrier
  have hadm (V : Type (max uF uV)) [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (GeneralLinear n F.Carrier) V)
      (hs : IsSmooth ρ) (hi : ρ.IsIrreducible) : IsAdmissible ρ :=
    (CuspidalSupport.cuspidalEmbedding F T n (SmoothRep.of ρ hs) hi).1
  have hPa : P.IsAdmissible := hadm P P.representation P.isSmooth hP.1
  have hAadm (i : Fin B.length) : (A i).IsAdmissible :=
    (CuspidalSupport.cuspidalEmbedding F T (B.size i) (A i) (hA i)).1
  have hQa : Q.IsAdmissible :=
    Parabolic.normalizedInductionAdmissibility F T B.reverse _
      (FiniteTensor.external (fun i : Fin B.reverse.length => (A i.rev).representation))
      (FiniteTensor.isAdmissible_external _ (fun i : Fin B.reverse.length => hAadm i.rev))
  obtain ⟨e⟩ := productDualReversal T n B A hA
  obtain ⟨d⟩ := nonempty_inverseTranspose_contragredient T hn P.representation hPa hP.1
  have hs := ((hP.comp_mulEquiv θ).of_equiv e).of_targetEquiv d
  have hcof := Langlands.GeneralLinear.compactOpen_cofinal_allFieldBZ F T n
  have hdual := isAdmissible_smoothContragredient_of_compact_cofinal hcof P.representation hPa
  have hh := head_of_dual_socle hcof hadm hQa hdual hs
  let bidual := (smoothBidual hPa.1).ofBijective
    ⟨smoothBidual_injective_of_compact_cofinal hcof P.representation hPa.1,
      smoothBidual_surjective_of_compact_cofinal hcof P.representation hPa⟩
  exact IsIrreducibleHead.of_targetEquiv hh bidual.symm

private theorem equivalent_heads {G : Type uG} [Group G]
    {V P Q : Type uV} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup P] [Module ℂ P] [AddCommGroup Q] [Module ℂ Q]
    {ρ : Representation ℂ G V} {π : Representation ℂ G P} {τ : Representation ℂ G Q}
    (hπ : IsIrreducibleHead ρ π) (hτ : IsIrreducibleHead ρ τ) :
    Nonempty (π.Equiv τ) := by
  obtain ⟨e⟩ := hπ.nonempty_headEquiv
  obtain ⟨f⟩ := hτ.nonempty_headEquiv
  exact ⟨e.symm.trans f⟩

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- Both strong segment relations have their classical decreasing-order descriptions. -/
theorem segmentOppositeEndpoints : SegmentOppositeEndpointsStatement.{uF, uV} F T := by
  let := T.topology
  intro Δ A hA P
  let B := BlockShape.uniform Δ.length Δ.rank Δ.rank_pos
  let C := T.segmentFactor Δ A
  let I := T.segmentInduced Δ A
  let J := T.segmentInducedDown Δ A
  have inc_to_dec (Q : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
      (hQ : IsIrreducibleSocle I.representation Q.representation) :
      IsIrreducibleHead J.representation Q.representation :=
    head_of_socle_reversed T Δ.degree_pos B (fun i => (C i).obj)
      (fun i => (C i).property.1) Q hQ
  have dec_to_inc (Q : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
      (hQ : IsIrreducibleSocle J.representation Q.representation) :
      IsIrreducibleHead I.representation Q.representation := by
    have hh := head_of_socle_reversed T Δ.degree_pos B.reverse (fun i => (C i.rev).obj)
      (fun i => (C i.rev).property.1) Q hQ
    have hrev : (fun i : Fin Δ.length => (C i.rev.rev).obj) = fun i => (C i).obj := by
      funext i
      rw [Fin.rev_rev]
    let e := (T.normalizedProductInductionFunctor B).mapIso (eqToIso hrev)
    exact hh.of_equiv (SmoothRep.equivOfIso e)
  have socle_inc (Q : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear Δ.degree F.Carrier))
      (hQ : T.IsSegmentSocle Δ Q) : IsIrreducibleSocle I.representation Q.representation := by
    obtain ⟨A', hA', h⟩ := hQ
    exact h.of_equiv (SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hA' hA))
  have hdec : HasIrreducibleSocle J.representation := by
    have hc (i : Fin Δ.length) :
        (⟨B.reverse.size i, B.reverse.positive i, (C i.rev).isoClass⟩ :
          CuspidalDatum.{uV, uF} T) = Δ.member i.rev :=
      congrArg (CuspidalDatum.mk (B.reverse.size i) (B.reverse.positive i))
        (T.segmentFactor_isRepresentedBy Δ hA i.rev)
    have hinj : Function.Injective (fun i =>
        (⟨B.reverse.size i, B.reverse.positive i, (C i.rev).isoClass⟩ :
          CuspidalDatum.{uV, uF} T)) := by
      intro i j he
      apply Fin.rev_injective
      exact Fin.ext (segment_member_injective T Δ ((hc i).symm.trans (he.trans (hc j))))
    exact regularCuspidalProductSocle T Δ.degree Δ.degree_pos B.reverse (fun i => C i.rev) hinj
  constructor
  · constructor
    · intro h
      exact inc_to_dec P (socle_inc P h)
    · intro h
      obtain ⟨Q, hQ⟩ := segmentSocleExistence T Δ
      have hI := socle_inc Q hQ
      obtain ⟨e⟩ := equivalent_heads (inc_to_dec Q hI) h
      exact ⟨A, hA, hI.of_targetEquiv e⟩
  · constructor
    · rintro ⟨A', hA', h⟩
      have hI := h.of_equiv (SmoothRep.equivOfIso (T.segmentInducedIsoOfRepresented Δ hA' hA))
      obtain ⟨V, _, _, ρ, hρ⟩ := hdec
      obtain ⟨j, hj, _⟩ := hρ.2
      let Q := SmoothRep.of ρ (isSmooth_of_injective j hj J.isSmooth)
      obtain ⟨e⟩ := equivalent_heads (dec_to_inc Q hρ) hI
      exact hρ.of_targetEquiv e
    · intro h
      exact ⟨A, hA, dec_to_inc P h⟩

end Langlands.AllFieldBZ.Classification
