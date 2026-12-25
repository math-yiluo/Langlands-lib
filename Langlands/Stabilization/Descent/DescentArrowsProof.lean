import Langlands.Stabilization.Descent.DescentArrows

/-! # Commutativity of the local and adelic descent diagrams -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic

universe u v w

namespace DescentSquare

variable (L : DescentSquare.{u})

private theorem killsFixed (c : L.U.C) : 1 = L.n (L.sharp.c (L.inc.c c)) := by
  apply L.inj
  rw [L.twist, L.fixed, div_eq_mul_inv, mul_inv_cancel, map_one]

private theorem localComparison : L.Commutes := by
  refine ⟨?_, ?_, ?_⟩
  · intro t
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L.U.boundaries t
    change L.target.classOf (L.q1.cycles (L.left12.cycles x)) =
      L.target.classOf (L.q2.cycles (L.inc.cycles x))
    apply congrArg L.target.classOf
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext (funext fun σ => ?_) ?_)
    · exact L.squareB (x.val.2.1 σ)
    · exact L.killsFixed x.val.2.2
  · intro t
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L.V.boundaries t
    change L.target.classOf (L.q1.cycles (L.left13.cycles x)) =
      L.target.classOf (L.q3.cycles (L.incSharp.cycles x))
    apply congrArg L.target.classOf
    apply Subtype.ext
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change 1 = L.n (L.incSharp.c x.val.2.2)
    obtain ⟨c,hc⟩ := L.onto x.val.2.2
    rw [← hc, L.squareC]
    exact L.killsFixed c
  · intro t
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective L.X.boundaries t
    rfl

private theorem via_eq {W : Type v} {M : W → DescentSquare.{u}}
    {K : ∀ v, Subgroup (M v).target.H0} {Q : Type w} [CommGroup Q]
    {reduce : Adeles M K →* Q} {D : ∀ v, CoeffComplex (M v).Γ}
    {f g : ∀ v, (D v).H0 → (M v).target.H0} {x y : Q}
    (h : Via M reduce D f g x y) (he : ∀ v t, f v t = g v t) : x = y := by
  obtain ⟨t,a,b,ha,hb,rfl,rfl⟩ := h
  apply congrArg reduce
  apply RestrictedProduct.ext
  intro v
  rw [ha, hb, he]

end DescentSquare

open DescentSquare

theorem descentArrows : DescentArrowsStatement.{u,v,w} := by
  refine ⟨localComparison, ?_⟩
  intro W M K Q _ _ reduce Q₁ Q₂ Q₃ _ _ _ _ _ _ R a b c hi hj hk
  exact ⟨fun i => via_eq (hi i) (fun v => (M v).localComparison.1),
    fun j => via_eq (hj j) (fun v => (M v).localComparison.2.1),
    fun k => via_eq (hk k) (fun v => (M v).localComparison.2.2)⟩

end Langlands.Stabilization.Descent
