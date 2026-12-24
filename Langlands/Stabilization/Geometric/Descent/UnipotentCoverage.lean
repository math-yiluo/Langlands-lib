import Langlands.Stabilization.Geometric.Descent.RawProjection

/-! # Coverage of rational pairs from unipotent classes of the descendant -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent.InvariantTerm.Rows

variable {F : Type u} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {K : ∀ i, Levels (G.component i).G} {X : InvariantTerm.{u,v,w,r} A e} (W : X.Rows K)

/-- All rational unipotent elements of the descendant occur up to conjugacy at `S`. -/
def CoversUnipotent : Prop := ∀ u : (X.H.component X.l).points,
  (X.H.component X.l).Unipotent u → ∃ b,
    IsConj (X.H.rationalAt S X.l u) (X.H.rationalAt S X.l (W.u b))

theorem complete_of_factorization (hc : RationalComponentRatioStatement.{u})
    (h : W.CoversUnipotent) (hf : ∀ p : RationalPair G X.i X.s,
      ∃ u : (X.H.component X.l).points, (X.H.component X.l).Unipotent u ∧
        p.element = X.s * rationalPoints.map X.E.inclusion u) : W.Complete := by
  intro p _
  obtain ⟨u, hu, hp⟩ := hf p
  obtain ⟨b, hb⟩ := h u hu
  obtain ⟨k, hk⟩ := isConj_iff.mp hb
  refine ⟨b, X.d.inclusion k, (X.d.inNeutral_iff hc _).mpr ⟨k, rfl⟩, ?_⟩
  rw [map_one, mul_one, RationalPair.unipotentAt, hp, inv_mul_cancel_left,
    RationalPair.unipotentAt, W.product, inv_mul_cancel_left,
    ← X.E.inclusion_rationalAt X.localizes, ← X.E.inclusion_rationalAt X.localizes]
  simpa only [MulAut.conj_apply, map_mul, map_inv] using congrArg X.d.inclusion hk

end Langlands.Stabilization.Geometric.Descent.InvariantTerm.Rows
