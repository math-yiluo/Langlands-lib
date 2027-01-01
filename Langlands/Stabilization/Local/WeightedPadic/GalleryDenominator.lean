import Langlands.Stabilization.Local.WeightedPadic.GenericWall
import Langlands.Stabilization.Local.WeightedPadic.IntertwiningLaurent
import Langlands.LinearAlgebra.GMFamiliesFaces

/-! # Removing the last crossing from a gallery of standard operators -/

noncomputable section
open Classical Filter Topology
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GMFamily Spectral TwistPolynomial

variable {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {R : Finset B} {a : Submodule ℝ B} {P Q : ↥(parabolics R a)}

namespace RationalChambers

/-- Move the target towards the source across one of its simple walls. -/
theorem last_crossing (hR : IsRootSet R) (ha : IsLeviSpace R a) (h : P ≠ Q) :
    ∃ (T : ↥(parabolics R a)) (β : B), Between P T Q ∧
      IsAdjacentAlong R a Q.val T.val (restrictedRoot a β) ∧
      T.val \ P.val ⊆ Q.val \ P.val ∧ β ∈ Q.val \ P.val ∧ β ∉ T.val := by
  obtain ⟨p,hp,hP⟩ := mem_parabolics_iff.mp P.prop
  let x : a := ⟨p,hp.1⟩
  obtain ⟨i,hi⟩ : ∃ i : simpleRoots a Q.val, ⟪(i : a),x⟫ < 0 := by
    by_contra! hn
    have hs : P.val ⊆ Q.val := hP.symm ▸ posSet_subset_of_simpleRoots_nonneg hR Q.prop x hn
    exact h (Subtype.ext (parabolic_eq_of_subset hR P.prop (parabolics_subset_faces R a Q.prop) hs))
  obtain ⟨U,hU,hu⟩ := exists_adjacentAlong hR ha Q.prop i.prop
  let T : ↥(parabolics R a) := ⟨U,hU⟩
  obtain ⟨β,hβ,he⟩ := Finset.mem_image.mp (Finset.mem_filter.mp i.prop).1
  have hβR : β ∈ R := Finset.mem_powerset.mp (Finset.mem_filter.mp Q.prop).1 hβ
  have hβP : β ∉ P.val := by
    rw [hP]
    intro h'
    apply hi.not_ge
    rw [← he, inner_restrictedRoot_subtype]
    exact (mem_posSet.mp h').2.le
  have hβT : β ∉ T.val := by
    obtain ⟨t,ht,ht'⟩ := mem_parabolics_iff.mp T.prop
    have hn := simpleRoot_pos (h := ⟨t,ht.1⟩) (ht' ▸ (show -i.val ∈ simpleRoots a T.val from hu.2.1))
    rw [inner_neg_left, neg_pos, ← he, inner_restrictedRoot_subtype] at hn
    rw [ht']
    exact fun htβ => hn.not_ge (mem_posSet.mp htβ).2.le
  have hb : Between P T Q := by
    rcases between_adjacent (P := Q) (Q := T) P hu with hbad|hb
    · exact False.elim (hβP ((hbad β hβR (iff_of_false hβP hβT)).mpr hβ))
    · exact hb
  refine ⟨T,β,hb,he.symm ▸ hu,?_,Finset.mem_sdiff.mpr ⟨hβ,hβP⟩,hβT⟩
  intro r hr
  obtain ⟨hrt,hrp⟩ := Finset.mem_sdiff.mp hr
  refine Finset.mem_sdiff.mpr ⟨?_,hrp⟩
  by_contra hn
  have hrR := Finset.mem_powerset.mp (Finset.mem_filter.mp T.prop).1 hrt
  exact hrp ((hb r hrR (iff_of_false hrp hn)).mpr hrt)

end RationalChambers

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

namespace TwistPolynomial

theorem FiniteExpansion.eq_unitary_open {f g : ComplexTwist Λ → V}
    (hf : FiniteExpansion f) (hg : FiniteExpansion g) {s : RealTorus Λ}
    (he : ∀ᶠ t in 𝓝 s, f (ComplexTwist.unitary t) = g (ComplexTwist.unitary t)) :
    ∀ z, f z = g z := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  suffices p - q = 0 by intro z; rw [hp,hq,sub_eq_zero.mp this]
  apply coeff_imaginary s
  filter_upwards [he] with t ht
  rw [hp,hq] at ht
  change laurent p (fun x => phase x t) = laurent q (fun x => phase x t) at ht
  rw [sub_eq_add_neg, laurent, Finsupp.sum_add_index' (by simp) (by simp [smul_add])]
  change laurent p _ + _ = _
  rw [ht, Finsupp.sum_neg_index (by simp)]
  simp [laurent, Finsupp.sum]

omit [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B] [Module ℝ E] in
theorem FiniteExpansion.prod_den (I : Finset B) (q : B → Λ →₀ ℂ) :
    FiniteExpansion (fun z => ∏ β ∈ I, laurent (q β) (twistValues z)) := by
  induction I using Finset.induction_on with
  | empty => simpa using (FiniteExpansion.const (Λ := Λ) (1 : ℂ))
  | @insert β I h ih =>
    simp only [Finset.prod_insert h]
    exact (FiniteExpansion.of_laurent (q β)).smul ih

variable {H K W : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup W] [NormedSpace ℂ W]

omit [Module ℝ E] in
theorem FiniteExpansion.comp_laurent (p : Λ →₀ (H →L[ℂ] K)) (q : Λ →₀ (K →L[ℂ] W)) :
    FiniteExpansion (fun z => (laurent q (twistValues z)).comp (laurent p (twistValues z))) := by
  let T := ContinuousLinearMap.compL ℂ H K W
  change FiniteExpansion (fun z => T (laurent q (twistValues z)) (laurent p (twistValues z)))
  simp only [laurent, Finsupp.sum, map_sum, map_smul, sum_apply, smul_apply,
    Finset.smul_sum, smul_smul, ← val_add]
  exact FiniteExpansion.sum _ _ fun i _ => FiniteExpansion.sum _ _ fun j _ =>
    FiniteExpansion.term (i+j) (T (q j) (p i))

end TwistPolynomial

variable {H K W : Type} [NormedAddCommGroup H] [NormedSpace ℂ H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A global cross identity with one scalar factor per listed root. -/
def HasRootDenominator (e : E ≃ₗ[ℝ] a) (I : Finset B) (A : IntertwinerFraction Λ H K) : Prop :=
  ∃ (p : Λ →₀ (H →L[ℂ] K)) (q : B → Λ →₀ ℂ),
    (∀ β ∈ I, q β ≠ 0 ∧ ∀ y ∈ (q β).support, ∃ c : ℝ, e y.val = c • restrictedRoot a β) ∧
    ∀ z : ComplexTwist Λ, (∏ β ∈ I, laurent (q β) (twistValues z)) • laurent A.num (twistValues z) =
      laurent A.den (twistValues z) • laurent p (twistValues z)

namespace HasRootDenominator
variable {e : E ≃ₗ[ℝ] a} {I J : Finset B} {β : B}

private theorem insert_factor (hs : I ⊆ J) (hj : β ∈ J) (hi : β ∉ I)
    (q : B → Λ →₀ ℂ) (d : Λ →₀ ℂ)
    (hq : ∀ r ∈ I, q r ≠ 0 ∧ ∀ y ∈ (q r).support, ∃ c : ℝ, e y.val = c • restrictedRoot a r)
    (hd : d ≠ 0) (he : ∀ y ∈ d.support, ∃ c : ℝ, e y.val = c • restrictedRoot a β) :
    ∃ q' : B → Λ →₀ ℂ,
      (∀ r ∈ J, q' r ≠ 0 ∧ ∀ y ∈ (q' r).support, ∃ c : ℝ, e y.val = c • restrictedRoot a r) ∧
      ∀ z, (∏ r ∈ J, laurent (q' r) (twistValues z)) = laurent d (twistValues z) *
        ∏ r ∈ I, laurent (q r) (twistValues z) := by
  let q' := fun r => if r = β then d else if r ∈ I then q r else Finsupp.single 0 1
  refine ⟨q',?_,?_⟩
  · intro r _
    by_cases hr : r = β
    · subst r
      simpa [q'] using And.intro hd he
    by_cases hr' : r ∈ I
    · simpa [q',hr,hr'] using hq r hr'
    simp only [q', ite_eq_right hr, ite_eq_right hr']
    refine ⟨by simp, fun y hy => ?_⟩
    have hy' : y = 0 := by simpa using hy
    exact ⟨0,by simp [hy']⟩
  · intro z
    rw [← Finset.prod_subset (Finset.insert_subset hj hs) (f := fun r => laurent (q' r) (twistValues z))
      (by
        intro r _ hr
        simp only [Finset.mem_insert, not_or] at hr
        simp [q',hr.1,hr.2,laurent]), Finset.prod_insert hi]
    congr 1
    · simp [q']
    · refine Finset.prod_congr rfl fun r hr => ?_
      have hrβ : r ≠ β := by rintro rfl; contradiction
      simp [q',hr,hrβ]

theorem of_constant {A : IntertwinerFraction Λ H K} (x : H →L[ℂ] K) {s : ComplexTwist Λ}
    (h : ∀ᶠ t in 𝓝 s, laurent A.den (twistValues t) ≠ 0 ∧ A.value (twistValues t) = x) :
    HasRootDenominator e ∅ A := by
  obtain ⟨p,hp⟩ := FiniteExpansion.const (Λ := Λ) x
  refine ⟨p,fun _ => 0,by simp,?_⟩
  simp only [Finset.prod_empty, one_smul, ← hp]
  refine (FiniteExpansion.of_laurent A.num).eq_of_eventually
    ((FiniteExpansion.of_laurent A.den).smul (FiniteExpansion.const x)) s ?_
  filter_upwards [h] with t ht
  rw [← ht.2]
  exact (smul_inv_smul₀ ht.1 _).symm

theorem extend {A : IntertwinerFraction Λ H K} {D : IntertwinerFraction Λ K W}
    {G : IntertwinerFraction Λ H W} (ha : HasRootDenominator e I A)
    (hs : I ⊆ J) (hj : β ∈ J) (hi : β ∉ I) (hd : D.den ≠ 0)
    (he : ∀ y ∈ D.den.support, ∃ c : ℝ, e y.val = c • restrictedRoot a β)
    (c : ℂ) (hc : c ≠ 0) {s : RealTorus Λ}
    (h : ∀ᶠ t in 𝓝 s, t ∈ A.regular ∧ t ∈ D.regular ∧ t ∈ G.regular ∧
      (D.imaginary t).comp (A.imaginary t) = c • G.imaginary t) :
    HasRootDenominator e J G := by
  obtain ⟨p,q,hq,hp⟩ := ha
  obtain ⟨q',hq',hd'⟩ := insert_factor hs hj hi q D.den hq hd he
  obtain ⟨p',hp'⟩ := (FiniteExpansion.const c⁻¹).smul (FiniteExpansion.comp_laurent p D.num)
  refine ⟨p',q',hq',?_⟩
  refine ((FiniteExpansion.prod_den J q').smul (FiniteExpansion.of_laurent G.num)).eq_unitary_open
    ((FiniteExpansion.of_laurent G.den).smul (FiniteExpansion.of_laurent p')) (s := s) ?_
  filter_upwards [h] with t ht
  obtain ⟨htA,htD,htG,hcomp⟩ := ht
  let z := ComplexTwist.unitary t
  let r := ∏ i ∈ I, laurent (q i) (twistValues z)
  have hpz : laurent p (twistValues z) = r • A.imaginary t := by
    have hn : laurent A.den (twistValues z) ≠ 0 := htA.1
    have hp₀ : r • laurent A.num (twistValues z) = laurent A.den (twistValues z) • laurent p (twistValues z) := hp z
    rw [← inv_smul_smul₀ hn (laurent p (twistValues z)), ← hp₀, smul_comm]
    rfl
  have eval {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [NormedAddCommGroup Y]
      [NormedSpace ℂ Y] (M : IntertwinerFraction Λ X Y) (hm : t ∈ M.regular) :
      laurent M.num (twistValues z) = laurent M.den (twistValues z) • M.imaginary t :=
    (smul_inv_smul₀ hm.1 _).symm
  change (∏ i ∈ J, laurent (q' i) (twistValues z)) • laurent G.num (twistValues z) =
    laurent G.den (twistValues z) • laurent p' (twistValues z)
  rw [hd', ← hp']
  dsimp only
  rw [hpz, eval D htD, eval G htG, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_smul, hcomp, smul_comm c⁻¹, smul_comm c⁻¹ r, inv_smul_smul₀ hc]
  rw [← smul_smul, smul_comm r, smul_comm (laurent D.den _)]

end HasRootDenominator
end Langlands.Stabilization.Local.WeightedPadic
