import Langlands.Stabilization.Descent.TamagawaDuality
import Langlands.Stabilization.Descent.TamagawaTriangleProof
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The last adelic kernel as the character group of a cokernel -/

noncomputable section

namespace Langlands.Stabilization.Descent

open TwistedElliptic Tamagawa

private theorem dual_kernel {A B X Y : Type*}
    [CommGroup A] [CommGroup B] [CommGroup X] [CommGroup Y]
    (f : A →* B) (g : Y →* X) (a : A ≃* (X →* ℂˣ)) (b : B →* (Y →* ℂˣ))
    (hb : Function.Injective b) (h : ∀ x y, b (f x) y = a x (g y)) :
    ∃ e : f.ker ≃* ((X ⧸ g.range) →* ℂˣ), ∀ x : f.ker, ∀ y : X,
      e x (QuotientGroup.mk' g.range y) = a x.val y := by
  have hker (x : A) : x ∈ f.ker ↔ g.range ≤ (a x).ker := by
    constructor
    · intro hx
      rintro _ ⟨y,rfl⟩
      change f x = 1 at hx
      change a x (g y) = 1
      rw [← h, hx, map_one]; rfl
    · intro he
      apply hb
      rw [map_one]
      exact MonoidHom.ext fun y => (h x y).trans (he ⟨y,rfl⟩)
  let d : f.ker →* ((X ⧸ g.range) →* ℂˣ) :=
    { toFun := fun x => QuotientGroup.lift _ (a x.val) ((hker _).mp x.property)
      map_one' := by
        apply QuotientGroup.monoidHom_ext
        apply MonoidHom.ext
        intro y
        change a 1 y = 1
        rw [map_one]; rfl
      map_mul' := by
        intro x z
        apply QuotientGroup.monoidHom_ext
        apply MonoidHom.ext
        intro y
        change a (x.val * z.val) y = a x.val y * a z.val y
        rw [map_mul]; rfl }
  have hd : Function.Bijective d := by
    constructor
    · intro x z hx
      apply Subtype.ext
      apply a.injective
      apply MonoidHom.ext
      intro y
      exact DFunLike.congr_fun hx (QuotientGroup.mk' g.range y)
    · intro χ
      obtain ⟨x,hx⟩ := a.surjective (χ.comp (QuotientGroup.mk' g.range))
      have hfx : x ∈ f.ker := by
        rw [hker, hx]
        intro y hy
        change χ (↑y : X ⧸ g.range) = 1
        rw [(QuotientGroup.eq_one_iff y).mpr hy, map_one]
      exact ⟨⟨x,hfx⟩,QuotientGroup.monoidHom_ext _ hx⟩
  exact ⟨MulEquiv.ofBijective d hd, fun _ _ => rfl⟩

/-- Duality for the adelic cokernel and evaluation on its representatives. -/
theorem tamagawaDuality : TamagawaDualityStatement := by
  intro F _ _ I G _ _ i R _ a b hv hd hb h
  obtain ⟨e,he⟩ := (tamagawaTriangle R hv hd).2.2
  obtain ⟨j,hj⟩ := dual_kernel (toTorus R).onH0 (dualRestriction R).onH0 a b hb h
  refine ⟨⟨e.trans j, fun x y => ?_⟩, ?_⟩
  · rw [MulEquiv.trans_apply, hj, he]
  · exact (Nat.card_congr (e.trans j).toEquiv).trans
      (CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity _ ℂ)

end Langlands.Stabilization.Descent
