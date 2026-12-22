import Langlands.Stabilization.Local.Weighted.EndoscopicIndex

/-! # Conjugation of the parameters and indices in weighted transfer -/

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Stabilization.Coefficient
open scoped Pointwise

universe u

namespace Langlands.Stabilization.Local.Weighted

/-- Dual-group identities for the change of variables in MW II.1.13.
In the first part `x` may normalize a Levi without belonging to its dual group.
In the second part it implements an equivalence on the ambient group. -/
def EndoscopicConjugacyLaws : Prop :=
  ∀ (W : Type u) [Group W] [TopologicalSpace W] (L : TwistedMatrixLGroup W)
    (a : W → ComplexGL L.n) (D : EndoscopicDatum L a) (x : ComplexGL L.n),
    (ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.group = D.group →
      (∀ w, x * D.cocycle w = D.cocycle w * x) →
      ∀ z ∈ center L.toMatrixLGroup, x * D.s * x⁻¹ = z * D.s →
        z ∈ fixedG L ∧
        ∀ (α : fixedG L ≃* fixedG L), (∀ t, (α t).val = x * t.val * x⁻¹) →
          ∀ (N : Subgroup (fixedG L)) [N.Normal], N.map α.toMonoidHom = N →
            ∃ e : Equiv.Perm (fixedG L ⧸ N), ∀ t : fixedG L, ∃ u : fixedG L,
              e (QuotientGroup.mk t) = QuotientGroup.mk u ∧
              x * (t.val * D.s) * x⁻¹ = u.val * D.s) ∧
    ∀ D' : EndoscopicDatum L a, D.IsEquivalence D' x →
      (D.IsElliptic ↔ D'.IsElliptic) ∧ matrixCenterIndex D = matrixCenterIndex D' ∧
      ∀ m, endoscopicFactor D.IsElliptic m (matrixCenterIndex D) =
        endoscopicFactor D'.IsElliptic m (matrixCenterIndex D')

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.EndoscopicConjugacyLaws
