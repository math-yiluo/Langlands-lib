import Langlands.Stabilization.Descent.TamagawaParameterCount
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Quotients by the three images and the size of their annihilator -/

namespace Langlands.Stabilization.Descent

universe u v

private theorem induced_equiv {G H : Type*} [CommGroup G] [CommGroup H]
    (f : G →* H) (hf : Function.Surjective f) (N : Subgroup G) (h : f.ker = N) :
    ∃ a : (G ⧸ N) ≃* H, ∀ x : G, a ↑x = f x := by
  subst N
  exact ⟨QuotientGroup.quotientKerEquivOfSurjective f hf, fun _ => rfl⟩

private theorem composite_kernel {A G H L : Type*}
    [CommGroup A] [CommGroup G] [CommGroup H] [CommGroup L]
    (q : A →* G) (f : G →* H) (g : H →* L) (h : g.ker = (f.comp q).range) :
    (g.comp f).ker = f.ker ⊔ q.range := by
  change g.ker.comap f = _
  rw [h, MonoidHom.range_comp, Subgroup.comap_map_eq, sup_comm]

private theorem annihilator_card {G : Type*} [CommGroup G] (N : Subgroup G)
    [N.FiniteIndex] : Nat.card {p : G →* ℂˣ // N ≤ p.ker} = Nat.card (G ⧸ N) := by
  let e : {p : G →* ℂˣ // N ≤ p.ker} ≃ ((G ⧸ N) →* ℂˣ) :=
    { toFun := fun p => QuotientGroup.lift N p.val p.property
      invFun := fun p => ⟨p.comp (QuotientGroup.mk' N), by
        intro x hx
        change p ↑x = 1
        rw [(QuotientGroup.eq_one_iff x).mpr hx, map_one]⟩
      left_inv := by intro p; apply Subtype.ext; ext x; rfl
      right_inv := by
        intro p
        apply MonoidHom.ext
        intro x
        induction x using QuotientGroup.induction_on with
        | _ y => rfl }
  exact (Nat.card_congr e).trans (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ)

/-- The local surjections identify the image in the first quotient.
The second quotient has the same size as its group of characters. -/
theorem tamagawaParameterCount : TamagawaParameterCountStatement.{u,v} := by
  intro Q₁ Q Q₂ H E Eint _ _ _ _ _ _ q₁ q₂ ι c Vout I J _ _ q₃ f π eV
    hι hιker hc hcker hf hπ hcomm N Q₀ hindex
  let p := c.comp ι
  have hp : Function.Surjective p := hc.comp hι
  have hker : p.ker = N := by
    rw [show p = c.comp ι from rfl, composite_kernel q₂ ι c hcker, hιker]
  have him : (p.comp q₃).range = eV.range := by
    apply le_antisymm
    · rintro _ ⟨x,rfl⟩
      exact ⟨π (fun v => f v (x v)), (hcomm x).symm⟩
    · rintro _ ⟨z,rfl⟩
      obtain ⟨y, rfl⟩ := hπ z
      choose x hx using fun v => hf v (y v)
      exact ⟨x, (hcomm x).trans (congrArg (fun t => eV (π t)) (funext hx))⟩
  let m := QuotientGroup.mk' eV.range
  have hm : Function.Surjective m := QuotientGroup.mk'_surjective _
  have hmker : m.ker = (p.comp q₃).range := (QuotientGroup.ker_mk' _).trans him.symm
  have hfinal : (m.comp p).ker = Q₀ := by
    rw [composite_kernel q₃ p m hmker, hker]
  obtain ⟨b, hb⟩ := induced_equiv _ (show Function.Surjective (m.comp p) from hm.comp hp)
    Q₀ hfinal
  exact ⟨induced_equiv p hp N hker, him, ⟨b, hb⟩,
    (annihilator_card Q₀).trans (Nat.card_congr b.toEquiv)⟩

end Langlands.Stabilization.Descent
