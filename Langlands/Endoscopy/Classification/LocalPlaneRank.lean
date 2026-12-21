import Langlands.Endoscopy.Classification.LocalAubertRank
import Langlands.Representation.Aubert.General.RationalEndpoint
import Langlands.Representation.Aubert.General.RationalCuspidalEigenvalueProof
import Langlands.Representation.Filtration.ExactConstituentMultiplicity

/-! # Detecting connected Aubert duals in split rank at most one -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup.RationalChart
open _root_.CategoryTheory SmoothRep Aubert.General Aubert.General.RationalPointFamily
open SmoothRep.FiniteLengthGrothendieckGroup SmoothRep.IrreducibleGrothendieckProof
open GroupScheme Langlands.VirtualRepresentation
open scoped Classical CategoryTheory.MonObj
universe a g r
variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (D : RationalChart k) {L : LocalGroup.{g}}
    (e : D.X ≃ₜ* L.X) (hc : ∀ x, x ∈ L.identity) (π σ : L.Irr.{g,max (a+1) r})

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
private theorem irrPullback : (SmoothRep.pullback e (L.model π)).IsIrreducible :=
  (isIrreducible_comp_continuousMulEquiv_iff _ e).mpr π.val.exists_eq.choose_spec.choose

/-- Normalized induction of the normalized Jacquet module of the packet
representative transported to the rational points. -/
def pointTerm (I : Finset D.Roots) :=
  let C := D.system.{a,r} (D.pointMeasure e)
  (inductionJacquetFunctor.{a,max (a+1) r} (C.h I) (C.closed I)).obj
    (SmoothRep.pullback e (L.model π))

private theorem pointLength (I : Finset D.Roots) :
    (D.pointTerm e π I).HasFiniteLength :=
  let C := D.system.{a,r} (D.pointMeasure e)
  inductionJacquet_hasFiniteLength.{a,a,max (a+1) r} C.P C.M C.U C.h C.closed C.finite I
    _ (hasFiniteLength_of_isIrreducible (D.irrPullback e π))

private def termClass (I : Finset D.Roots) :=
  ofRepresentation (D.pointTerm e π I) (D.pointLength e π I)

set_option maxHeartbeats 500000 in
private theorem termClass_top : D.termClass e π Finset.univ = D.pointClass e π := by
  let C := D.system.{a,r} (D.pointMeasure e)
  have hp : C.P Finset.univ = ⊤ :=
    parabolic_univ_eq_top D.i D.ν standardCocharacter D.reductive D.maximal D.generic
  have hu : C.U Finset.univ = ⊥ := unipotent_univ_eq_bot D.i D.ν
  have ht := inductionJacquet_hasFiniteLength.{a,a,max (a+1) r} C.P C.M C.U C.h C.closed C.finite
    Finset.univ _ (hasFiniteLength_of_isIrreducible (D.irrPullback e π))
  unfold termClass pointTerm pointClass
  exact inductionJacquetClass_of_top_bot.{a,max (a+1) r} (H := D.X) (C.h Finset.univ)
    (C.closed Finset.univ) (C.unimodular Finset.univ) hp hu (SmoothRep.pullback e (L.model π))
    (hasFiniteLength_of_isIrreducible (D.irrPullback e π)) ht

private theorem termClass_sum :
    ∑ I : Finset D.Roots, (-1 : ℤ) ^ I.card • D.termClass e π I =
      (-1 : ℤ) ^ ((D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π)).card •
        D.pointClass e ((D.atGroup e hc).dual π) := by
  refine Eq.trans ?_ (D.atGroup_class e hc π)
  let C := D.system.{a,r} (D.pointMeasure e)
  exact (alternatingOperator_ofRepresentation.{a,a,max (a+1) r}
    C.P C.M C.U C.h C.closed C.finite (SmoothRep.pullback e (L.model π))
    (hasFiniteLength_of_isIrreducible (D.irrPullback e π))).symm

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
private def pointLabel :=
  irreducibleIsoClass (SmoothRep.pullback e (L.model π))
    ((isIrreducible_comp_continuousMulEquiv_iff _ e).mpr π.val.exists_eq.choose_spec.choose)

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
private theorem pointLabel_injective : Function.Injective (D.pointLabel.{a,g,r} e) := by
  intro ρ τ h
  obtain ⟨i⟩ := (irreducibleIsoClass_eq_iff
    ((isIrreducible_comp_continuousMulEquiv_iff _ e).mpr ρ.val.exists_eq.choose_spec.choose)
    ((isIrreducible_comp_continuousMulEquiv_iff _ e).mpr τ.val.exists_eq.choose_spec.choose)).mp h
  let j := (pullbackSymmIso e (L.model ρ)).symm ≪≫
    (pullbackFunctor e.symm).mapIso i ≪≫ pullbackSymmIso e (L.model τ)
  exact Subtype.ext (ρ.val.exists_eq.choose_spec.choose_spec.symm.trans
    (((irreducibleIsoClass_eq_iff ρ.val.exists_eq.choose_spec.choose
      τ.val.exists_eq.choose_spec.choose).mpr ⟨j⟩).trans τ.val.exists_eq.choose_spec.choose_spec))

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
private theorem pointClass_coeff :
    factorMap (D.pointClass e π) (D.pointLabel e σ) = if π = σ then 1 else 0 := by
  unfold pointClass
  rw [factorMap_ofRepresentation, compositionFactors_irreducible _
    ((isIrreducible_comp_continuousMulEquiv_iff _ e).mpr π.val.exists_eq.choose_spec.choose)]
  change generator (D.pointLabel e π) (D.pointLabel e σ) = _
  rw [generator, Finsupp.single_apply, (D.pointLabel_injective e).eq_iff]
  split <;> simp_all

omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] in
private theorem roots_bound : Fintype.card D.Roots ≤ splitTorusRank D.T := by
  have h := (standardLeviCentralDirections.1 k D.G D.reductive D.T D.i D.maximal D.ν
    D.generic (simpleRelativeRoots D.i D.ν) (Set.Subset.refl _)).2.2.2.2
  change _ + Nat.card D.Roots = _ at h
  rw [Nat.card_eq_fintype_card] at h
  omega

/-- The minimal induction-Jacquet term has a constituent distinct from
the input label. Both models are pulled back along the same chart. -/
def OtherConstituent : Prop :=
  π ≠ σ ∧ IsSubquotient (SmoothRep.pullback e (L.model σ)) (D.pointTerm e π ∅)

private theorem coefficient_pos (h : D.OtherConstituent e π σ) :
    0 < factorMap (D.termClass e π ∅) (D.pointLabel e σ) :=
  (factorMap_coefficient_pos_iff _ (D.pointLength e π ∅) _ (D.irrPullback e σ)).mpr h.2

private theorem support_detect (hr : Fintype.card D.Roots ≤ 1)
    (h : D.OtherConstituent e π σ) :
    (D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π) = ∅ ∧
    (D.atGroup e hc).dual π = σ := by
  have hp := D.coefficient_pos e π σ h
  have hr1 : Fintype.card D.Roots = 1 := by
    by_contra hn
    have hu : (∅ : Finset D.Roots) = Finset.univ :=
      Finset.eq_univ_of_card _ (by rw [Finset.card_empty]; omega)
    rw [hu, D.termClass_top, D.pointClass_coeff, ite_eq_right h.1] at hp
    exact (lt_irrefl _ hp)
  have hn : (∅ : Finset D.Roots) ≠ Finset.univ := by
    intro he
    have := congrArg Finset.card he
    simp [hr1] at this
  have hu : (Finset.univ : Finset (Finset D.Roots)) = {∅, Finset.univ} := by
    symm
    apply Finset.eq_univ_of_card
    rw [Finset.card_pair hn, Fintype.card_finset, hr1]
    decide
  have hs := D.termClass_sum e hc π
  rw [hu, Finset.sum_pair hn, Finset.card_empty, pow_zero, one_smul, Finset.card_univ,
    hr1, pow_one, neg_one_smul, D.termClass_top, ← sub_eq_add_neg] at hs
  have ha := congrArg (fun x => factorMap x (D.pointLabel e σ)) hs
  simp only [map_sub, Finsupp.sub_apply, map_smul, Finsupp.smul_apply,
    smul_eq_mul, D.pointClass_coeff, ite_eq_right h.1, sub_zero] at ha
  let I := (D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π)
  change _ = (-1 : ℤ) ^ I.card * _ at ha
  have hi : I.card ≤ 1 := (Finset.card_le_univ _).trans hr
  split at ha
  · rename_i he
    refine ⟨Finset.card_eq_zero.mp (show I.card = 0 from ?_), he⟩
    by_contra hne
    rw [show I.card = 1 by omega, pow_one, mul_one] at ha
    omega
  · rw [mul_zero] at ha
    omega

theorem minimal_rank (h : D.PointSeries e ∅ π) :
    (D.atGroup e hc).rank π = splitTorusRank D.T := by
  rw [D.atGroup_rank_of_series e hc π h, standardLevi, ← D.exponent_eq]
  unfold ConnectedSystem.exponent centerRank
  rw [Finset.card_empty, Nat.sub_zero, Nat.sub_add_cancel D.roots_bound]

/-- In relative rank at most one a second constituent detects both the
minimal cuspidal support and the actual dual label. -/
theorem dual_of_other (hr : Fintype.card D.Roots ≤ 1)
    (h : D.OtherConstituent e π σ) :
    D.PointSeries e ∅ π ∧ (D.atGroup e hc).dual π = σ ∧
    (D.atGroup e hc).rank π = splitTorusRank D.T := by
  obtain ⟨hi, hd⟩ := D.support_detect e hc π σ hr h
  have hs := D.pointSeries_support e hc π
  rw [hi] at hs
  exact ⟨hs, hd, D.minimal_rank e hc π hs⟩

theorem dual_of_no_roots (hr : Fintype.card D.Roots = 0) :
    D.PointSeries e ∅ π ∧ (D.atGroup e hc).dual π = π ∧
    (D.atGroup e hc).rank π = splitTorusRank D.T := by
  let : IsEmpty D.Roots := Fintype.card_eq_zero_iff.mp hr
  have hs := D.pointSeries_support e hc π
  have hi : (D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π) = ∅ :=
    Subsingleton.elim _ _
  rw [hi] at hs
  refine ⟨hs, ?_, D.minimal_rank e hc π hs⟩
  have ht := D.termClass_sum e hc π
  rw [Fintype.sum_unique, Subsingleton.elim (default : Finset D.Roots) Finset.univ,
    D.termClass_top, Finset.card_univ, hr, hi, Finset.card_empty, pow_zero, one_smul, one_smul] at ht
  have he := congrArg (fun x => factorMap x (D.pointLabel e π)) ht
  simp only [D.pointClass_coeff, ite_true] at he
  split at he
  · assumption
  · contradiction

/-- At the zero endpoint the old and new labels agree. In split rank one
the new label occurs in the minimal term and differs from the old one. -/
def PlaneConstituent (d : ℕ) : Prop :=
  splitTorusRank D.T = d / 2 ∧ (if d / 2 = 0 then π = σ else D.OtherConstituent e π σ)

theorem planeConstituent_dual {d : ℕ} (hd : d ≤ 2) (h : D.PlaneConstituent e π σ d) :
    D.PointSeries e ∅ π ∧ (D.atGroup e hc).dual π = σ ∧ (D.atGroup e hc).rank π = d / 2 := by
  obtain ⟨hr, hh⟩ := h
  have hb := D.roots_bound
  rw [← hr]
  split at hh
  · subst σ
    exact D.dual_of_no_roots e hc π (by omega)
  · exact D.dual_of_other e hc π σ (by omega) hh

end Langlands.Endoscopy.Classification.LocalGroup.RationalChart
