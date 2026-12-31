import Langlands.Stabilization.Descent.DescentAssembly

/-! # Proof of the change to the rational summation order -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Global Filter DescentAssembly
open scoped Classical

universe u v

namespace DescentAssembly.Family

variable {F : Type} [Field F] [NumberField F] {P : DescentPlaces F} {V : Finset (Place F)}
  {R : Finset P.D.Y} (Y : Family.{u,v} P V R)

private abbrev Pairs := Σ h, Y.Profiles h

private def changeIndex
    (rel : ∀ d : R, ∀ h, P.RelevantAt V (Y.A h) (P.profile V d.val) → P.Relevant (Y.A h) d.val) :
    (Σ d : R, Y.Indices d) ≃ (Σ t : Y.Pairs, Lift P V R t.2.val) where
  toFun p := ⟨⟨p.2.val, ⟨P.profile V p.1.val, fun v => p.2.property v.val⟩⟩, ⟨p.1, rfl⟩⟩
  invFun p := ⟨p.2.val, ⟨p.1.1, rel p.2.val p.1.1 (p.2.property.symm ▸ p.1.2.property)⟩⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨h, ⟨x, hx⟩⟩, ⟨d, e⟩⟩
    change P.profile V d.val = x at e
    subst x
    rfl

private def term (W : Finset (Place F)) (t : Y.Pairs) (d : Lift P V R t.2.val) : ℂ :=
  (Y.o t.1).factor * ((↑(Y.m d.val).mass : ℂ) * ((Nat.card (Y.U W d.val) : ℂ)⁻¹ *
    ∑ a, (Y.weight W d.val a : ℂ) * (Y.o t.1).unipotent ((Y.row t.1 t.2).test W d a)))

private lemma exchange {H U : Type} [Fintype H] [Fintype U] (m k : ℂ) (l : H → ℂ)
    (w : U → ℂ) (f : U → H → ℂ) :
    (∑ h, l h * (m * (k * ∑ a, w a * f a h))) = m * (k * ∑ a, w a * ∑ h, l h * f a h) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => ?_
  ring

variable [Fintype (P.Profile V)]

private lemma reorder (W : Finset (Place F))
    (rel : ∀ d : R, ∀ h, P.RelevantAt V (Y.A h) (P.profile V d.val) → P.Relevant (Y.A h) d.val) :
    (∑ t : Y.Pairs, ∑ d, Y.term W t d) = Y.rationalSum W := by
  rw [← Fintype.sum_sigma' (Y.term W), ← (Y.changeIndex rel).sum_comp, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro d _
  exact exchange (↑(Y.m d).mass) (Nat.card (Y.U W d) : ℂ)⁻¹
    (fun h : Y.Indices d => (Y.o h.val).factor) (fun a => (Y.weight W d a : ℂ))
    (fun a h => (Y.o h.val).unipotent (Y.test W d a h))

private lemma expand (hU : DescentUniformStatement.{u,0,0}) (hc : Y.Comparisons) :
    ∀ᶠ W in atTop, V ⊆ W ∧ (∑ h, Y.localSum h) = ∑ t : Y.Pairs, ∑ d, Y.term W t d := by
  have hu := hU V Y.Pairs (fun t => (Y.o t.1).group.stable) (fun t => Lift P V R t.2.val)
    (fun _ W d => Y.U W d.val) (fun t => Y.row t.1 t.2) (fun _ d => Y.m d.val) Y.C
    (fun t => Y.c t.2.val) (fun t => (hc t.1 t.2).1) (fun t => (hc t.1 t.2).2.1)
    (fun t => (hc t.1 t.2).2.2.1)
  have hw : ∀ᶠ W in atTop, ∀ t : Y.Pairs, ∀ d a,
      (Y.row t.1 t.2).weight W d a = Y.weight W d.val a :=
    eventually_all.mpr fun t => (hc t.1 t.2).2.2.2
  filter_upwards [hu, hw] with W huW hwW
  refine ⟨huW.1, ?_⟩
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro h _
  rw [localSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have e := (huW.2 ⟨h, x⟩).2 (Y.o h).unipotent
  rw [show (Y.C : ℂ) * (Y.o h).factor * ((Y.c x.val : ℂ) * (Y.o h).unipotent (Y.row h x).transfer) =
        (Y.o h).factor * (↑(Y.C * Y.c x.val) * (Y.o h).unipotent (Y.row h x).transfer) by
        rw [Complex.ofReal_mul]; ring, e, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [hwW ⟨h, x⟩ d, term]

end DescentAssembly.Family

theorem descentAssembly : DescentAssemblyStatement := by
  intro hR hU F _ _ P V _ X _ point hi hfin hX
  obtain ⟨_, _, existsR, restrictR⟩ := hR P V X point hi hfin hX
  refine ⟨existsR, ?_⟩
  intro R e Y ha hc
  filter_upwards [Y.expand hU hc] with W hW
  refine ⟨hW.1, hW.2.trans (Y.reorder W ?_)⟩
  exact fun d h => (((restrictR R e).2 (Y.A h) (ha h)).1 d.val (e.1 d.property)).mpr

end Langlands.Stabilization.Descent
