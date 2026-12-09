import Langlands.Representation.Smooth.IrreducibleCompositionFactors
import Langlands.Representation.Smooth.ConstituentSupport
import Langlands.Representation.Aubert.IrreducibleImageAssembly
import Langlands.Representation.Filtration.ZeroFactorDeletionProof
import Langlands.Representation.Filtration.ExactConstituentExtraction
import Langlands.Representation.Classification.SegmentHeadSupportStep
import Langlands.Representation.Derivative.LevelCalculus
import Langlands.Representation.Filtration.RepresentationLength

/-! # Counting composition factors with a prescribed property -/

noncomputable section

open CategoryTheory

namespace Langlands.SmoothRep.ClassCount

open IrreducibleGrothendieckProof IrreducibleOperator VirtualRepresentation

attribute [local instance] Classical.propDecidable

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]

/-- A property of smooth representations that is invariant under isomorphism, read on
isomorphism classes of irreducible representations. -/
def classPred (P : SmoothRep.{0, uG, uV} ℂ G → Prop)
    (hP : ∀ {A B : SmoothRep.{0, uG, uV} ℂ G}, (A ≅ B) → P A → P B) :
    IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop :=
  Quotient.lift (fun A => P A.val) (fun _ _ ⟨e⟩ => propext ⟨hP e, hP e.symm⟩)

/-- The class predicate at the class of an irreducible representation is the property itself. -/
theorem classPred_irreducibleIsoClass (P : SmoothRep.{0, uG, uV} ℂ G → Prop)
    (hP : ∀ {A B : SmoothRep.{0, uG, uV} ℂ G}, (A ≅ B) → P A → P B)
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsIrreducible) :
    classPred P hP (irreducibleIsoClass A hA) ↔ P A :=
  Iff.rfl

/-- The number of composition factors of `A`, with multiplicity, whose class satisfies `Q`. -/
def count (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) : ℤ :=
  (compositionFactors A).sum (fun x k => if Q x then k else 0)

/-- A count is a sum over any finite set of classes containing the composition factors. -/
theorem count_eq_sum_of_subset (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) {S : Finset (IrreducibleIsoClass.{0, uG, uV} ℂ G)}
    (hS : (compositionFactors A).support ⊆ S) :
    count Q A = ∑ x ∈ S, (if Q x then compositionFactors A x else 0) := by
  unfold count
  rw [Finsupp.sum_of_support_subset _ hS]
  intro x _
  simp

/-- Counts are nonnegative. -/
theorem count_nonneg (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) : 0 ≤ count Q A := by
  rw [count_eq_sum_of_subset Q A (subset_refl _)]
  apply Finset.sum_nonneg
  intro x _
  split_ifs
  · exact compositionFactors_effective A x
  · exact le_rfl

/-- Isomorphic representations have the same counts. -/
theorem count_eq_of_iso (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A B : FiniteLengthObject.{0, uG, uV} ℂ G) (e : A.val ≅ B.val) : count Q A = count Q B := by
  unfold count
  rw [compositionFactors_eq_of_equiv A B (equivOfIso e)]

/-- Additivity along short exact sequences. -/
theorem count_shortExact (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A B C : FiniteLengthObject.{0, uG, uV} ℂ G)
    (f : A.val.representation.IntertwiningMap B.val.representation)
    (g : B.val.representation.IntertwiningMap C.val.representation)
    (h : IsShortExact f g) :
    count Q B = count Q A + count Q C := by
  let S := (compositionFactors A).support ∪ (compositionFactors B).support ∪
    (compositionFactors C).support
  rw [count_eq_sum_of_subset Q A (S := S) (by intro x hx; simp [S, hx]),
    count_eq_sum_of_subset Q B (S := S) (by intro x hx; simp [S, hx]),
    count_eq_sum_of_subset Q C (S := S) (by intro x hx; simp [S, hx]),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [compositionFactors_shortExact A B C f g h, Finsupp.add_apply]
  split_ifs
  · rfl
  · simp

/-- Coefficientwise comparison of composition factors bounds the counts. -/
theorem count_le_of_coeff_le (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A B : FiniteLengthObject.{0, uG, uV} ℂ G)
    (hle : ∀ x, compositionFactors A x ≤ compositionFactors B x) :
    count Q A ≤ count Q B := by
  let S := (compositionFactors A).support ∪ (compositionFactors B).support
  rw [count_eq_sum_of_subset Q A (S := S) (by intro x hx; simp [S, hx]),
    count_eq_sum_of_subset Q B (S := S) (by intro x hx; simp [S, hx])]
  apply Finset.sum_le_sum
  intro x _
  split_ifs
  · exact hle x
  · exact le_rfl

/-- Composition multiplicities increase along injective intertwiners. -/
theorem coeff_le_of_injective (A B : FiniteLengthObject.{0, uG, uV} ℂ G)
    (i : A.val.representation.IntertwiningMap B.val.representation) (hi : Function.Injective i) :
    ∀ x, compositionFactors A x ≤ compositionFactors B x := by
  intro x
  obtain ⟨τ, hτ, rfl⟩ := IrreducibleIsoClass.exists_eq x
  rw [compositionFactors_apply A τ hτ, compositionFactors_apply B τ hτ]
  exact_mod_cast jordanHolderInjectiveMonotonicity ℂ G A.val.obj B.val.obj τ.obj i hi _ _
    (compositionMultiplicity_witness A τ) (compositionMultiplicity_witness B τ)

/-- Composition multiplicities decrease along surjective intertwiners. -/
theorem coeff_le_of_surjective (A B : FiniteLengthObject.{0, uG, uV} ℂ G)
    (q : A.val.representation.IntertwiningMap B.val.representation) (hq : Function.Surjective q) :
    ∀ x, compositionFactors B x ≤ compositionFactors A x := by
  intro x
  obtain ⟨τ, hτ, rfl⟩ := IrreducibleIsoClass.exists_eq x
  rw [compositionFactors_apply A τ hτ, compositionFactors_apply B τ hτ]
  exact_mod_cast jordanHolderSurjectiveMonotonicity ℂ G A.val.obj B.val.obj τ.obj q hq _ _
    (compositionMultiplicity_witness A τ) (compositionMultiplicity_witness B τ)

/-- Counts increase along injective intertwiners. -/
theorem count_le_of_injective (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A B : FiniteLengthObject.{0, uG, uV} ℂ G)
    (i : A.val.representation.IntertwiningMap B.val.representation) (hi : Function.Injective i) :
    count Q A ≤ count Q B :=
  count_le_of_coeff_le Q A B (coeff_le_of_injective A B i hi)

/-- Counts decrease along surjective intertwiners. -/
theorem count_le_of_surjective (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A B : FiniteLengthObject.{0, uG, uV} ℂ G)
    (q : A.val.representation.IntertwiningMap B.val.representation) (hq : Function.Surjective q) :
    count Q B ≤ count Q A :=
  count_le_of_coeff_le Q B A (coeff_le_of_surjective A B q hq)

/-- The count of an irreducible representation. -/
theorem count_irreducible (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : SmoothRep.{0, uG, uV} ℂ G) (hA : A.IsIrreducible) :
    count Q ⟨A, hasFiniteLength_of_isIrreducible hA⟩ =
      if Q (irreducibleIsoClass A hA) then 1 else 0 := by
  unfold count
  rw [compositionFactors_irreducible A hA]
  simp [generator, Finsupp.sum_single_index]

/-- An irreducible subquotient whose class satisfies `Q` contributes to the count. -/
theorem one_le_count_of_isSubquotient (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) (X : SmoothRep.{0, uG, uV} ℂ G)
    (hX : X.IsIrreducible) (hsub : IsSubquotient X A.val) (hQ : Q (irreducibleIsoClass X hX)) :
    1 ≤ count Q A := by
  have hpos : 0 < compositionFactors A (irreducibleIsoClass X hX) := by
    rw [compositionFactors_apply A X hX]
    exact_mod_cast (compositionMultiplicity_pos_iff_isSubquotient A X hX).mpr hsub
  have hmem : irreducibleIsoClass X hX ∈ (compositionFactors A).support :=
    Finsupp.mem_support_iff.mpr hpos.ne'
  rw [count_eq_sum_of_subset Q A (subset_refl _)]
  calc (1 : ℤ) ≤ (if Q (irreducibleIsoClass X hX) then
        compositionFactors A (irreducibleIsoClass X hX) else 0) := by
        simp only [hQ, ↓reduceIte]; omega
    _ ≤ _ := by
      apply Finset.single_le_sum (f := fun x => if Q x then compositionFactors A x else 0)
        _ hmem
      intro x _
      split_ifs
      · exact compositionFactors_effective A x
      · exact le_rfl

/-- The count of a representation with a finite filtration whose graded pieces are zero or
irreducible is the number of irreducible pieces whose class satisfies `Q`. -/
theorem count_of_filtration (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) {l : ℕ} (s : ObjectRepFiltration A.val.obj l)
    (h : ∀ j, Subsingleton (s.smoothGradedObject j) ∨ (s.smoothGradedObject j).IsIrreducible) :
    count Q A = ((Finset.univ.filter (fun j : Fin l =>
      ∃ hj : (s.smoothGradedObject j).IsIrreducible,
        Q (irreducibleIsoClass (s.smoothGradedObject j) hj))).card : ℤ) := by
  obtain ⟨r, e, t, ht⟩ := ObjectRepFiltration.zeroFactorDeletionTheorem ℂ G A.val.obj l s
    (fun j => (s.smoothGradedObject j).IsIrreducible)
    (fun j hj => (h j).resolve_right hj)
  have hirr : ∀ j : Fin r, (gradedSmooth t j).IsIrreducible := fun j =>
    isIrreducible_of_equiv (Classical.choice (ht j)).symm (e j).property
  have hs : t.HasSimpleFactors := hirr
  have hclass : ∀ j : Fin r, irreducibleIsoClass (gradedSmooth t j) (hirr j) =
      irreducibleIsoClass (s.smoothGradedObject (e j).val) (e j).property :=
    fun j => irreducibleIsoClass_eq_of_equiv _ _ (Classical.choice (ht j))
  unfold count
  rw [compositionFactors_eq_series A t hs]
  unfold seriesClass
  rw [← Finsupp.sum_finsetSum_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> simp)]
  simp only [generator, Finsupp.sum_single_index, ite_self]
  simp_rw [hclass]
  rw [Finset.sum_boole]
  congr 1
  apply Finset.card_bij (fun j _ => (e j).val)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact ⟨(e j).property, hj⟩
  · intro j _ j' _ hjj
    exact e.injective (Subtype.ext hjj)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨hj1, hj2⟩ := hj
    refine ⟨e.symm ⟨j, hj1⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact hj2
    · simp

/-- Counts are monotone in the predicate. -/
theorem count_mono {Q R : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop} (h : ∀ x, Q x → R x)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) : count Q A ≤ count R A := by
  rw [count_eq_sum_of_subset Q A (subset_refl _), count_eq_sum_of_subset R A (subset_refl _)]
  apply Finset.sum_le_sum
  intro x _
  by_cases hQ : Q x
  · simp only [hQ, h x hQ, ↓reduceIte, le_refl]
  · by_cases hR : R x
    · simp only [hQ, hR, ↓reduceIte]
      exact compositionFactors_effective A x
    · simp only [hQ, hR, ↓reduceIte, le_refl]

/-- A count splits along a second predicate. -/
theorem count_split (Q R : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) :
    count Q A = count (fun x => Q x ∧ R x) A + count (fun x => Q x ∧ ¬ R x) A := by
  rw [count_eq_sum_of_subset Q A (subset_refl _),
    count_eq_sum_of_subset (fun x => Q x ∧ R x) A (subset_refl _),
    count_eq_sum_of_subset (fun x => Q x ∧ ¬ R x) A (subset_refl _), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hQ : Q x <;> by_cases hR : R x <;> simp [hQ, hR]

/-- A subsingleton representation has no composition factors. -/
theorem count_eq_zero_of_subsingleton (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) [Subsingleton A.val] : count Q A = 0 := by
  have hz : ∀ x, compositionFactors A x = 0 := by
    intro x
    obtain ⟨τ, hτ, rfl⟩ := IrreducibleIsoClass.exists_eq x
    rw [compositionFactors_apply A τ hτ]
    have hn : ¬ 0 < compositionMultiplicity A τ := by
      rw [compositionMultiplicity_pos_iff_isSubquotient A τ hτ]
      intro hsub
      obtain ⟨C, i, q, hi, hq⟩ := isSubquotient_iff_exists.mp hsub
      have : Subsingleton C := ⟨fun u v => hi (Subsingleton.elim _ _)⟩
      have : Subsingleton τ := ⟨fun u v => by
        obtain ⟨u', rfl⟩ := hq u
        obtain ⟨v', rfl⟩ := hq v
        rw [Subsingleton.elim u' v']⟩
      have : τ.representation.IsIrreducible := hτ
      have hne := CuspidalSupport.nontrivial_of_isIrreducible τ.representation
      exact not_subsingleton τ.obj ‹_›
    simp only [Nat.cast_eq_zero]
    omega
  rw [count_eq_sum_of_subset Q A (subset_refl _)]
  apply Finset.sum_eq_zero
  intro x _
  simp [hz x]

/-- A representation with a positive count is nontrivial. -/
theorem nontrivial_of_one_le_count (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) (h : 1 ≤ count Q A) : Nontrivial A.val := by
  by_contra hn
  have : Subsingleton A.val := not_nontrivial_iff_subsingleton.mp hn
  rw [count_eq_zero_of_subsingleton] at h
  omega

/-- Counts are monotone along subquotients. -/
theorem count_le_of_isSubquotient (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A B : FiniteLengthObject.{0, uG, uV} ℂ G) (h : IsSubquotient B.val A.val) :
    count Q B ≤ count Q A := by
  obtain ⟨C, i, q, hi, hq⟩ := isSubquotient_iff_exists.mp h
  have hC : C.HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective i hi A.2
  exact (count_le_of_surjective Q ⟨C, hC⟩ B (hom q) hq).trans
    (count_le_of_injective Q ⟨C, hC⟩ A (hom i) hi)

/-- The count of a finite-length representation is the count of a subrepresentation plus the
count of the quotient. -/
theorem count_sub_add_quotient (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G) (C : SmoothRep.{0, uG, uV} ℂ G) (j : C ⟶ A.val)
    (hj : Function.Injective (hom j)) :
    ∃ (hC : C.HasFiniteLength) (hQ : (quotient A.val (hom j).range).HasFiniteLength),
      count Q A = count Q ⟨C, hC⟩ + count Q ⟨_, hQ⟩ := by
  have hC : C.HasFiniteLength :=
    Aubert.ZelevinskyHighestDerivative.hasFiniteLength_of_injective j hj A.2
  have hE := Derivative.LevelCalculus.isShortExact_mkQ j hj
  have hQ : (quotient A.val (hom j).range).HasFiniteLength :=
    IsFiniteLength.of_surjective
      (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _
        (hom (mkQ A.val (hom j).range))) A.2 hE.surjective
  exact ⟨hC, hQ, count_shortExact Q ⟨C, hC⟩ A ⟨_, hQ⟩ (hom j) (hom (mkQ A.val (hom j).range))
    ⟨hE.injective, hE.surjective, hE.exact⟩⟩

/-- A nontrivial finite-length representation with at most one composition factor is
irreducible. -/
theorem isIrreducible_of_count_le_one (A : FiniteLengthObject.{0, uG, uV} ℂ G)
    [Nontrivial A.val] (h : count (fun _ => True) A ≤ 1) : A.val.IsIrreducible := by
  obtain ⟨C, hC, j, hj⟩ := Classification.SegmentHeadSupport.exists_irreducible_subrepresentation A.2
  by_cases hs : Function.Surjective (hom j)
  · exact isIrreducible_of_iso
      (mkIso (Representation.IntertwiningMap.ofBijective (hom j) ⟨hj, hs⟩)) hC
  · exfalso
    obtain ⟨hCf, hQf, hsum⟩ := count_sub_add_quotient (fun _ => True) A C j hj
    have hE := Derivative.LevelCalculus.isShortExact_mkQ j hj
    have hQne : Nontrivial (quotient A.val (hom j).range) := by
      obtain ⟨v, hv⟩ : ∃ v, v ∉ Set.range (hom j) := by
        by_contra hall
        exact hs (fun w => by
          by_contra hw
          exact hall ⟨w, hw⟩)
      refine ⟨⟨hom (mkQ A.val (hom j).range) v, 0, fun h0 => hv ?_⟩⟩
      have hker : v ∈ LinearMap.ker (hom (mkQ A.val (hom j).range)).toLinearMap := h0
      rw [← hE.exact] at hker
      exact hker
    obtain ⟨D, hD, j', hj'⟩ :=
      Classification.SegmentHeadSupport.exists_irreducible_subrepresentation hQf
    have h1 : count (fun _ => True) ⟨C, hCf⟩ = 1 := by
      rw [count_irreducible _ C hC]
      simp
    have h2 : 1 ≤ count (fun _ => True) ⟨_, hQf⟩ :=
      one_le_count_of_isSubquotient _ ⟨_, hQf⟩ D hD
        (isSubquotient_iff_exists.mpr ⟨D, j', 𝟙 D, hj', fun v => ⟨v, rfl⟩⟩) trivial
    omega

/-- A count vanishes when no irreducible subquotient has a class satisfying the predicate. -/
theorem count_eq_zero_of_forall (Q : IrreducibleIsoClass.{0, uG, uV} ℂ G → Prop)
    (A : FiniteLengthObject.{0, uG, uV} ℂ G)
    (h : ∀ (X : SmoothRep.{0, uG, uV} ℂ G) (hX : X.IsIrreducible), IsSubquotient X A.val →
      ¬ Q (irreducibleIsoClass X hX)) : count Q A = 0 := by
  rw [count_eq_sum_of_subset Q A (subset_refl _)]
  apply Finset.sum_eq_zero
  intro x hx
  obtain ⟨τ, hτ, rfl⟩ := IrreducibleIsoClass.exists_eq x
  have hpos : 0 < compositionFactors A (irreducibleIsoClass τ hτ) :=
    lt_of_le_of_ne (compositionFactors_effective A _) (Finsupp.mem_support_iff.mp hx).symm
  rw [compositionFactors_apply A τ hτ] at hpos
  have hsub := (compositionMultiplicity_pos_iff_isSubquotient A τ hτ).mp (by exact_mod_cast hpos)
  simp [h τ hτ hsub]

/-- The total count of a finite-length representation is its length. -/
theorem count_true_eq_of_repLength : ∀ (m : ℕ) (A : FiniteLengthObject.{0, uG, uV} ℂ G),
    repLength A.val.representation = m → count (fun _ => True) A = m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro A hA
    by_cases hnt : Nontrivial A.val
    · obtain ⟨C, hC, j, hj⟩ :=
        Classification.SegmentHeadSupport.exists_irreducible_subrepresentation A.2
      obtain ⟨hCf, hQf, hsum⟩ := count_sub_add_quotient (fun _ => True) A C j hj
      have hE := Derivative.LevelCalculus.isShortExact_mkQ j hj
      have hlen := repLength_eq_add_of_exact (hom j) (hom (mkQ A.val (hom j).range))
        hE.injective hE.surjective hE.exact
      have hC1 : repLength C.representation = 1 := repLength_eq_one_iff.mpr hC
      rw [hA, hC1] at hlen
      have hne : repLength (quotient A.val (hom j).range).representation ≠ ⊤ := by
        intro htop
        rw [htop] at hlen
        simp at hlen
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp hne
      rw [← hk] at hlen
      have hmk : m = 1 + k := by exact_mod_cast hlen
      have hcq := ih k (by omega) ⟨_, hQf⟩ hk.symm
      have hc1 : count (fun _ => True) ⟨C, hCf⟩ = 1 := by
        rw [count_irreducible _ C hC]
        simp
      rw [hsum, hc1, hcq, hmk]
      push_cast
      ring
    · have : Subsingleton A.val := not_nontrivial_iff_subsingleton.mp hnt
      have h0 : repLength A.val.representation = 0 := repLength_eq_zero_iff.mpr this
      rw [hA] at h0
      have hm : m = 0 := by exact_mod_cast h0
      rw [count_eq_zero_of_subsingleton, hm]
      simp

end Langlands.SmoothRep.ClassCount
