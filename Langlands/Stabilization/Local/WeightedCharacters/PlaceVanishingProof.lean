import Langlands.Stabilization.Local.WeightedCharacters.PlaceVanishing
import Langlands.Stabilization.Local.WeightedCharacters.PlaceCharacterProof
import Langlands.Stabilization.Local.WeightedCharacters.NonrelevantDescentProof

/-! # Vanishing in the two cases of MW X.4.7 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Descent Coefficient Endoscopy.SimultaneousTransfer MeasureTheory Classical Finset

universe u v w k r i b t x a e y n

private lemma LocalCharacter.cancel {V : Type w} [Group V] [TopologicalSpace V] {Y : Type b}
    (B : LocalCharacter.{u,v,w,r,i,b} V Y) (f : B.A.Q) (h : Y)
    (hr : B.NonrelevantInduction.{u,v,w,r,i,b,e,y,n} f h) : B.endoscopic f h = 0 := by
  unfold endoscopic CentreTranslates.sum
  by_cases hs : Nonempty ↥B.C.S
  · obtain ⟨j⟩ := hs
    obtain ⟨E, _, _, _, q, blocks, hb, hd⟩ := hr j
    have hz := (nonrelevantDescent.{u,v,0,w,r,i,e,y,n}.2 (B.tests h j) f (E := E)).2
      univ blocks (fun d _ => hb d) hd
    refine Eq.trans ?_ hz
    unfold NonrelevantTests.induced
    rw [← sum_attach (B.tests h j).upper, univ_eq_attach]
    refine sum_congr rfl fun s _ => ?_
    have hj : B.choose j s.val = s := by simp [choose, s.property]
    change (B.C.G s).weight B.C.M * B.value f h s =
      (B.C.G (B.choose j s.val)).weight B.C.M * B.value f h (B.choose j s.val)
    rw [hj]
  · exact sum_eq_zero fun s _ => (hs ⟨s⟩).elim

namespace AuxiliaryCharacter

variable {F : Type} [Field F] [NumberField F] {W : Type k} [Group W] [TopologicalSpace W]
  {s : LeviSeries F W} [Fintype s.Fixed] {ι : Type t} [Fintype ι]
  {V : ι → Type w} [∀ v, Group (V v)] [∀ v, TopologicalSpace (V v)] {Y : ι → Type b}
  (D : AuxiliaryCharacter.{u,v,w,k,r,i,b,t} s V Y) {H : Type a} [MeasurableSpace H]
  (μ : Measure H) (height : H → ∀ v, Y v) (f : D.A.Q)

private def integrand (h : H) := ∑ j : s.Fixed, (iLevi (s.D (s.project j)) s.E : ℂ) *
  ∑ l, (D.splitting j l).factor * D.term height f j l h

omit [MeasurableSpace H] in
private lemma identify (h : H) (g : RegularExpansion s ι) (hr : D.Realizes height f h g) :
    g.value = D.integrand height f h := by
  obtain ⟨e, he, hj⟩ := hr
  unfold RegularExpansion.value integrand
  rw [finsum_eq_sum_of_support_subset (s := univ.map e) (fun z => (g.p z).initial) (by
    intro z hz
    by_contra ho
    exact hz (he z (fun ⟨j, hj⟩ => ho (mem_map.mpr ⟨j, mem_univ _, hj⟩)))), sum_map]
  refine sum_congr rfl fun j _ => ?_
  obtain ⟨hd, a, ha, hq⟩ := hj j
  rw [RegularInduction.initial, hd]
  congr 1
  rw [← sum_attach, ← univ_eq_attach]
  refine Fintype.sum_of_injective a a.injective _ _ ha ?_
  intro Z
  obtain ⟨hc, q, hq, hv⟩ := hq Z
  rw [hc, term, hq, SemiGlobal.evaluate, PiTensorProduct.lift.tprod]
  simp_rw [hv]
  rfl

private lemma integrate (hi : ∀ j l, Integrable (D.term height f j l) μ) :
    D.endoscopic μ height f = ∫ h, D.integrand height f h ∂μ := by
  have hl (j : s.Fixed) (l : D.L j) := (hi j l).const_mul (D.splitting j l).factor
  unfold integrand endoscopic stable
  rw [integral_finsetSum univ (fun j _ => (integrable_finsetSum _ (fun l _ => hl j l)).const_mul _)]
  refine sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_finsetSum univ (fun l _ => hl j l)]
  simp_rw [integral_const_mul]

end AuxiliaryCharacter

theorem placeVanishing : PlaceVanishingStatement.{u,v,w,k,r,i,b,t,x,a,e,y,n} := by
  constructor
  · intro W _ _ ι _ V _ _ Λ _ Y δ D H _ μ height f z hz ht hc hn
    obtain ⟨v, hv⟩ := hn
    rw [((placeCharacter D μ height).2.2 f z hz ht hc).2.1, PlaceCharacter.split]
    refine sum_eq_zero fun l _ => ?_
    have hzero (h : H) := prod_eq_zero (mem_univ v) (f := fun w =>
      (D.localAt w (l w)).endoscopic (z w (l w)) (height h w))
      (LocalCharacter.cancel _ _ _ (hv (l v) h))
    simp_rw [hzero, integral_zero, mul_zero]
  · intro haux F _ _ W _ _ s _ ι _ _ V _ _ Y D H _ μ height f hb hi hr
    rw [D.integrate μ height f hi]
    refine Eq.trans (integral_congr_ae ?_) (integral_zero H ℂ (μ := μ))
    filter_upwards [hr] with h hh
    obtain ⟨g, hg, htr⟩ := hh
    exact (D.identify height f h g hg).symm.trans ((haux (s := s) (V := ι) hb).1 g htr)

end Langlands.Stabilization.Local.WeightedCharacters
