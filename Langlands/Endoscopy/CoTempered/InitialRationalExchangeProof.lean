import Langlands.Endoscopy.CoTempered.InitialRationalExchange
import Langlands.Representation.Aubert.General.RationalCorollary110bProof
import Langlands.Representation.Aubert.General.CanonicalRationalTargetBridgesProof
import Langlands.Representation.Filtration.ExactConstituentMultiplicity

/-! # Identifying the exchanged constituents from the exact induction class -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification SmoothRep Aubert.General Aubert.General.RationalPointFamily
open SmoothRep.FiniteLengthGrothendieckGroup SmoothRep.IrreducibleGrothendieckProof
open scoped Classical CategoryTheory.MonObj

universe u g r

section Factors
variable {G : Type u} [Group G] [TopologicalSpace G]
    {A P Q R S : SmoothRep.{0,u,r} ℂ G}
    {hA : A.HasFiniteLength} {hP : P.HasFiniteLength} {hQ : Q.HasFiniteLength}
    {hR : R.HasFiniteLength} {hS : S.HasFiniteLength}

private theorem length_simple (hi : P.IsIrreducible) (hp : P.HasFiniteLength) :
    compositionLength (ofRepresentation P hp) = 1 := by
  simp only [compositionLength, LinearMap.comp_apply, factorMap_ofRepresentation,
    compositionFactors_irreducible P hi]
  simp [VirtualRepresentation.extend, VirtualRepresentation.generator]

private theorem two_reducible (ip : P.IsIrreducible) (iq : Q.IsIrreducible)
    (h : ofRepresentation A hA = ofRepresentation P hP + ofRepresentation Q hQ) :
    ¬ A.IsIrreducible := by
  intro ia
  have hl := congrArg compositionLength h
  rw [map_add, length_simple ip, length_simple iq, length_simple ia] at hl
  norm_num at hl

private theorem first_occurs (ip : P.IsIrreducible)
    (h : ofRepresentation A hA = ofRepresentation P hP + ofRepresentation Q hQ) :
    P.IsSubquotient A := by
  apply (factorMap_coefficient_pos_iff A hA P ip).mp
  rw [h, map_add, Finsupp.add_apply]
  refine add_pos_of_pos_of_nonneg ?_ (factorMap_coefficient_nonneg Q hQ _)
  simp [factorMap_ofRepresentation, compositionFactors_irreducible P ip,
    VirtualRepresentation.generator]

private theorem named_exchange (f : FiniteLengthGrothendieckGroup.{0,u,r} ℂ G →
      FiniteLengthGrothendieckGroup.{0,u,r} ℂ G)
    (ip : P.IsIrreducible)
    (h : ofRepresentation A hA = ofRepresentation P hP + ofRepresentation Q hQ)
    (hs : HasTwoConstituents A R S)
    (he : f (ofRepresentation R hR) = ofRepresentation S hS ∧
      f (ofRepresentation S hS) = ofRepresentation R hR) :
    f (ofRepresentation P hP) = ofRepresentation Q hQ ∧
      f (ofRepresentation Q hQ) = ofRepresentation P hP := by
  have hsum := h.symm.trans (hs.class_eq hA hR hS)
  have hp := (factorMap_coefficient_pos_iff A hA P ip).mpr (first_occurs ip h)
  rw [hs.class_eq hA hR hS, map_add, Finsupp.add_apply, factorMap_ofRepresentation,
    factorMap_ofRepresentation, compositionFactors_irreducible R hs.1,
    compositionFactors_irreducible S hs.2.1] at hp
  have hor : P.irreducibleIsoClass ip = R.irreducibleIsoClass hs.1 ∨
      P.irreducibleIsoClass ip = S.irreducibleIsoClass hs.2.1 := by
    by_contra! hn
    simp [VirtualRepresentation.generator, Ne.symm hn.1,
      Ne.symm hn.2] at hp
  rcases hor with hpr | hps
  · obtain ⟨e⟩ := (irreducibleIsoClass_eq_iff_nonempty_equiv ip hs.1).mp hpr
    have hr := ofRepresentation_eq_of_equiv hP hR e
    rw [hr] at hsum
    rw [hr, add_left_cancel hsum]
    exact he
  · obtain ⟨e⟩ := (irreducibleIsoClass_eq_iff_nonempty_equiv ip hs.2.1).mp hps
    have ht := ofRepresentation_eq_of_equiv hP hS e
    rw [ht, add_comm (ofRepresentation R hR)] at hsum
    rw [ht, add_left_cancel hsum]
    exact he.symm

end Factors

private theorem transfer_sign {M : Type*} [AddCommGroup M] (n : ℕ) {x y : M}
    (h : (-1 : ℤ)^n • x = y) : x = (-1 : ℤ)^n • y := by
  rw [← h]
  rcases neg_one_pow_eq_or ℤ n with h | h <;> simp [h]

set_option maxHeartbeats 1800000 in
/-- Rank-one exchange for either specified packet label. -/
theorem initialRationalExchange : InitialRationalExchangeStatement.{u,g,r} := by
  intro k _ _ _ _ D L e hc π τ J hJ C σ hi cusp he
  have ip : (SmoothRep.pullback e (L.model π)).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ e).mpr π.val.exists_eq.choose_spec.choose
  have iq : (SmoothRep.pullback e (L.model τ)).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ e).mpr τ.val.exists_eq.choose_spec.choose
  unfold LocalGroup.RationalChart.pointClass at he
  have hred := two_reducible ip iq he
  have hcus := (isCorollaryLeviCuspidal_iff_isLeviCuspidal.{u,u,max (u+1) r} (P := C.P) (M := C.M)
    (U := C.U) (hU := C.closed) J (C.hM J) (C.hL J) σ).mpr cusp
  obtain ⟨R, S, hseq, hex⟩ := canonicalRationalCorollary110b_of_rational.{u,r}
    rationalCorollary110b k D.G D.reductive D.T D.i D.maximal D.ν D.generic
    dynamicInductionFiniteLength dynamicJacquetFiniteLength J
    (by rw [Subsingleton.elim (Classical.decEq D.Roots) (inferInstance : DecidableEq D.Roots)]
        exact hJ)
    ⟨σ, hasFiniteLength_of_isIrreducible hi⟩ hi hcus hred
  have hh := named_exchange (hR := R.property) (hS := S.property)
    (fun x => (-1 : ℤ)^J.card • C.op x) ip he hseq hex
  constructor
  · exact (D.atGroup_dual_iff e hc π τ).mpr
      ⟨J, ⟨ip, σ, hi, cusp, first_occurs ip he⟩, transfer_sign J.card hh.1⟩
  · rw [add_comm] at he
    exact (D.atGroup_dual_iff e hc τ π).mpr
      ⟨J, ⟨iq, σ, hi, cusp, first_occurs iq he⟩, transfer_sign J.card hh.2⟩

end Langlands.Endoscopy.CoTempered
