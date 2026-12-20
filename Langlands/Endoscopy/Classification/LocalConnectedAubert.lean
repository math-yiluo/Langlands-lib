import Langlands.Endoscopy.Classification.LocalAubertModels
import Langlands.Representation.Aubert.General.SharpInvolutionReduction
import Langlands.Representation.Aubert.General.SupportCategoryStatements
import Langlands.Representation.Character.ExactK0Character

/-! # The connected Aubert calculation on the local packet models -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open CategoryTheory HarmonicAnalysis SmoothRep Aubert.General
open SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical
universe g i r

variable {L : LocalGroup.{g}}

private theorem separates_of_signed_classes
    (D : Module.End ℤ (FiniteLengthGrothendieckGroup.{0,g,r} ℂ L.X))
    (hinv : D.comp D = LinearMap.id) (π σ : L.Irr.{g,r})
    (A B : SmoothRep.{0,g,r} ℂ L.X) (ha : A.HasFiniteLength) (hb : B.HasFiniteLength)
    (m n : ℕ)
    (hπ : D (ofRepresentation (L.model π) (hasFiniteLength_of_isIrreducible
        π.val.exists_eq.choose_spec.choose)) = (-1 : ℤ)^m • ofRepresentation A ha)
    (hσ : D (ofRepresentation (L.model σ) (hasFiniteLength_of_isIrreducible
        σ.val.exists_eq.choose_spec.choose)) = (-1 : ℤ)^n • ofRepresentation B hb)
    (e : Nonempty (A ≅ B)) : π = σ := by
  have hp := π.val.exists_eq.choose_spec.choose
  have hs := σ.val.exists_eq.choose_spec.choose
  have lp := hasFiniteLength_of_isIrreducible hp
  have ls := hasFiniteLength_of_isIrreducible hs
  have inj : Function.Injective D := Function.LeftInverse.injective (g := D)
    (fun x => LinearMap.congr_fun hinv x)
  obtain ⟨e⟩ := e
  rw [ofRepresentation_eq_of_equiv ha hb (equivOfIso e)] at hπ
  have he : ofRepresentation (L.model π) lp = ofRepresentation (L.model σ) ls := by
    have hcases : D (ofRepresentation (L.model π) lp) = D (ofRepresentation (L.model σ) ls) ∨
        D (ofRepresentation (L.model π) lp) = - D (ofRepresentation (L.model σ) ls) := by
      rw [hπ, hσ]
      rcases neg_one_pow_eq_or ℤ m with hm | hm <;>
        rcases neg_one_pow_eq_or ℤ n with hn | hn <;> simp [hm, hn]
    rcases hcases with h | h
    · exact inj h
    · rw [← map_neg] at h
      exact (ofRepresentation_ne_neg_irreducible _ _ lp hs ls (inj h)).elim
  obtain ⟨u⟩ := (ofRepresentation_eq_irreducible_iff _ _ lp hs ls).mp he
  exact Subtype.ext (π.val.exists_eq.choose_spec.choose_spec.symm.trans
    ((irreducibleIsoClass_eq_of_equiv hp hs u).trans σ.val.exists_eq.choose_spec.choose_spec))

variable (L) (ι : Type i) [Fintype ι] [LinearOrder ι] [NonarchimedeanGroup L.X]

/-- Standard parabolics and connected Aubert results on the very group and
carrier universe used for the packet labels. -/
structure ConnectedSystem where
  connected : ∀ x, x ∈ L.identity
  P : Finset ι → Subgroup L.X
  M : Finset ι → Subgroup L.X
  U : Finset ι → Subgroup L.X
  h : ∀ J, IsSemidirectDecomposition (P J) (M J) (U J)
  closed : ∀ J, IsClosed (U J : Set L.X)
  unimodular : ∀ J, IsUnimodularModulus (U J) (closed J)
  hP : Monotone P
  hU : Antitone U
  hM : ∀ I, IsClosed (M I : Set L.X)
  hL : ∀ (I : Finset ι) (K : Finset I),
    IsSemidirectDecomposition ((P (leviIndex I K)).subgroupOf (M I))
      ((M (leviIndex I K)).subgroupOf (M I)) ((U (leviIndex I K)).subgroupOf (M I))
  assoc : Finset ι → Finset ι → L.X → Prop
  refl : ∀ I, assoc I I 1
  finite : ∀ J, ParabolicFiniteLength.{g, max g i r} (h J) (closed J)
  adm : ∀ A : SmoothRep.{0,g,max g i r} ℂ L.X, A.HasFiniteLength → A.IsAdmissible
  series : CuspidalSeriesExistenceTarget.{i,g,max i r} P M U h closed hM hL
  simple : SharpIrreducibleTarget.{i,g,r} P M U h closed unimodular hP hU hM hL
  formula : SharpClassFormulaTarget.{i,g,r} P M U h closed unimodular hP hU hM hL assoc
  involutive : (alternatingOperator.{i,g,max i r} P M U h closed finite).comp
    (alternatingOperator.{i,g,max i r} P M U h closed finite) = LinearMap.id

namespace ConnectedSystem
variable {L ι} (C : ConnectedSystem.{g,i,r} L ι)

/-- A cuspidal support index of the selected irreducible representative. -/
def support (π : L.Irr.{g,max g i r}) : Finset ι :=
  (C.series (L.model π) π.val.exists_eq.choose_spec.choose).choose

/-- The terminal cokernel in degree equal to the number of omitted roots. -/
def terminal (π : L.Irr.{g,max g i r}) : SmoothRep.{0,g,max g i r} ℂ L.X :=
  StandardComplex.sharpObject.{i,g,max i r} C.P C.M C.U C.h C.closed C.unimodular C.hP C.hU
    (L.model π) (C.support π)

theorem terminal_simple (π : L.Irr.{g,max g i r}) : (C.terminal π).IsIrreducible :=
  C.simple _ _ (C.series (L.model π) π.val.exists_eq.choose_spec.choose).choose_spec

abbrev length (π : L.Irr.{g,r}) : (L.model π).HasFiniteLength :=
  hasFiniteLength_of_isIrreducible π.val.exists_eq.choose_spec.choose

abbrev op := alternatingOperator.{i,g,max i r} C.P C.M C.U C.h C.closed C.finite

theorem op_class (π : L.Irr.{g,max g i r}) :
    C.op (ofRepresentation (L.model π) (length π)) =
    (-1 : ℤ) ^ (C.support π).card • ofRepresentation (C.terminal π)
      (hasFiniteLength_of_isIrreducible (C.terminal_simple π)) :=
  C.formula C.finite (C.support π) (L.model π)
    (IsInCuspidalSeries.isInSupportCategory (IsAssociate := C.assoc) (C.refl _)
      (C.series (L.model π) π.val.exists_eq.choose_spec.choose).choose_spec) _ _

theorem separates (π σ : L.Irr.{g,max g i r}) (h : Nonempty (C.terminal π ≅ C.terminal σ)) :
    π = σ :=
  separates_of_signed_classes C.op C.involutive π σ _ _ _ _ _ _ (C.op_class π) (C.op_class σ) h

/-- A normalized parabolic induction of the normalized Jacquet module. -/
def term (π : L.Irr.{g,max g i r}) (I : Finset ι) :=
  (inductionJacquetFunctor.{g,max i r} (C.h I) (C.closed I)).obj (L.model π)

theorem term_length (π : L.Irr.{g,max g i r}) (I : Finset ι) : (C.term π I).HasFiniteLength :=
  inductionJacquet_hasFiniteLength.{i,g,max i r} C.P C.M C.U C.h C.closed C.finite I
    (L.model π) (length π)

/-- The split-center convention with `z` the ambient split-center dimension. -/
def exponent (z : ℕ) (I : Finset ι) := z + (Fintype.card ι - I.card)

omit [LinearOrder ι] in
private theorem sign_change (z : ℕ) (I : Finset ι) :
    (-1 : ℤ) ^ (z + Fintype.card ι) * (-1 : ℤ) ^ I.card = (-1 : ℤ) ^ exponent z I := by
  rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (exponent z I)]
  have := Finset.card_le_univ I
  unfold exponent
  congr 1
  omega

/-- The actual sum over all standard parabolics for the fixed test measure. -/
def inner (z : ℕ) (π : L.Irr.{g,max g i r}) : Distribution L.X :=
  ∑ I : Finset ι, (-1 : ℤ) ^ exponent z I •
    Character.distribution L.haar (C.term π I).representation (C.adm _ (C.term_length π I))

/-- Terminal smooth models with the ordinary virtual distribution. -/
def models (z : ℕ) : AubertModels.{g,max g i r} L where
  sharp := C.terminal
  irreducible := C.terminal_simple
  admissible π := C.adm _ (hasFiniteLength_of_isIrreducible (C.terminal_simple π))
  separates := C.separates
  rank π := exponent z (C.support π)
  inner := C.inner z
  outer _ := 0

variable [L.haar.Regular]

theorem inner_eq (z : ℕ) (π : L.Irr.{g,max g i r}) :
    C.inner z π = (-1 : ℤ) ^ (z + Fintype.card ι) •
      Character.exactK0DistributionCharacter L.haar C.adm
        (C.op (ofRepresentation (L.model π) (length π))) := by
  unfold op
  rw [alternatingOperator_ofRepresentation, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [map_zsmul, Character.exactK0DistributionCharacter_ofRepresentation, smul_smul, sign_change]
  rfl

theorem computes (z : ℕ) (π : L.Irr.{g,max g i r}) : (C.models z).Computes π := by
  apply AubertModels.Computes.of_connected _ π C.connected
  intro f
  change C.inner z π f = (-1 : ℂ) ^ exponent z (C.support π) *
    Character.distribution L.haar (C.terminal π).representation
      (C.adm _ (hasFiniteLength_of_isIrreducible (C.terminal_simple π))) f
  rw [C.inner_eq, C.op_class, map_zsmul, Character.exactK0DistributionCharacter_ofRepresentation,
    smul_smul, sign_change, LinearMap.smul_apply, zsmul_eq_mul]
  simp

end ConnectedSystem
end Langlands.Endoscopy.Classification.LocalGroup
