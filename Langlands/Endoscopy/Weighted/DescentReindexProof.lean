import Langlands.Endoscopy.Weighted.DescentReindex

/-! # Reindexing the two weighted descent sums: the proof -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe u v w l k

open Finset

/-- A sum over a subtype is the full sum when the summand vanishes off the
subtype. -/
private lemma sum_subtype_of_ne {α : Type*} [Fintype α] (c : α → Prop)
    {_ : Fintype (Subtype c)} (g : α → ℂ) (h : ∀ a, g a ≠ 0 → c a) :
    ∑ a : Subtype c, g a.val = ∑ a, g a := by
  classical
  rw [← Finset.sum_subtype (univ.filter c) (by simp) g,
    Finset.sum_filter_of_ne fun a _ => h a]

/-- A sum through a map from a finite type, with each value weighted by
the size of its fibre. -/
private lemma sum_comp_of_card_fibre {C S : Type*} [Fintype C] [Fintype S]
    (e : C → S) (F G : S → ℂ) (h : ∀ y, (Nat.card {x // e x = y} : ℂ) * F y = G y) :
    ∑ x, F (e x) = ∑ y, G y := by
  classical
  rw [← Fintype.sum_fiberwise' e F]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [← h y, Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, nsmul_eq_mul]

/-- The change of indices from (13) to (16) in Waldspurger §6.3: the barred
sum through the surjection with fibre sizes `n`, and the epsilon sum through
the bijection. -/
theorem descentReindex : DescentReindexStatement.{u, v, w, l, k} := by
  intro T B Λ C _ _ _ _ D _ barred _ ε _ dI dJ Z n eI eJ hsurj hfib hbij sI sJ
  classical
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ (sum_comp_of_card_fibre eI
      (fun y => ((dI y.1 * ((barred y.1).coefficient y.2.val : ℝ) / n y.1 : ℝ) : ℂ) *
        sI y.1 y.2.val)
      (fun y => (dI y.1 : ℂ) * (((barred y.1).coefficient y.2.val : ℂ) * sI y.1 y.2.val))
      ?_).symm
    · rw [Fintype.sum_sigma]
      unfold barredDescentSum endoscopicRegularSum
      refine Fintype.sum_congr _ _ fun L => ?_
      rw [Finset.mul_sum]
      refine (sum_subtype_of_ne (fun _ => dI L ≠ 0)
        (fun p => (dI L : ℂ) * (((barred L).coefficient p : ℂ) * sI L p)) ?_).symm
      intro p hp h0
      apply hp
      simp [h0]
    · intro y
      obtain ⟨x, hx⟩ := hsurj y
      have : Nonempty {x // eI x = y} := ⟨⟨x, hx⟩⟩
      have hn : (n y.1 : ℂ) ≠ 0 := by
        rw [← hfib y]
        exact_mod_cast (Nat.card_pos (α := {x // eI x = y})).ne'
      rw [hfib y]
      push_cast
      field_simp
  · refine Eq.trans ?_ (hbij.sum_comp
      (fun y : (Σ q : D.inducedElliptic, {L : ε q.val // dJ q.val L ≠ 0}) =>
        ((((D.coefficient y.1 : ℝ) * stableDescentCoeff (dJ y.1.val y.2.val)
          (D.induced y.1.val) D.M' (Z y.1.val y.2.val) : ℝ) : ℂ) * sJ y.1 y.2.val))).symm
    rw [Fintype.sum_sigma]
    unfold epsilonDescentSum endoscopicRegularSum
    refine Fintype.sum_congr _ _ fun q => ?_
    rw [Finset.mul_sum]
    refine Eq.trans ?_ (sum_subtype_of_ne (fun L => dJ q.val L ≠ 0)
      (fun L => ((((D.coefficient q : ℝ) * stableDescentCoeff (dJ q.val L)
          (D.induced q.val) D.M' (Z q.val L) : ℝ) : ℂ) * sJ q L)) ?_).symm
    · refine Fintype.sum_congr _ _ fun L => ?_
      push_cast
      ring
    · intro L hL h0
      apply hL
      simp [stableDescentCoeff, h0]

end Langlands.Endoscopy.Weighted
