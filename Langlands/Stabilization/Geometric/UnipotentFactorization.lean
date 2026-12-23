import Langlands.Stabilization.Geometric.UnipotentLifts

/-! # Splitting rational unipotent orbital lifts across two sets of places -/

open Langlands.Global
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u v w r t

namespace Langlands.Stabilization.Geometric

/-- A rational orbit in the unipotent range splits uniquely into its
original and added classes. These contain the corresponding restrictions
of the rational unipotent factor. The split enhancement of any family of
lifts is unique and retains the entire family of measures and ratios. -/
def UnipotentFactorizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] [DecidableEq (Place F)]
    {A : CoefficientCase.{u,v,w,r} F} {S : Finset (Place F)} (Y : A.Enlargement S),
    (∀ a : Descent.RationalOrbit A.ζ S, Y.D.orbital a.orbitalClass ∈ Y.D.Γunip →
      let z : A.G.Points S := ⟨A.G.indices S a.i, A.G.rationalAt S a.i (a.s⁻¹ * a.x)⟩
      ∃ (c : A.ζ.OrbitalClass A.V) (k : A.Z.unramifiedClasses A.V S),
        a.orbitalClass = Y.P.productClass c k ∧ A.D.orbital c ∈ A.D.Γunip ∧
        A.G.restrictPoints Y.P.subset z ∈ c.val ∧
        A.G.restrictPoints Finset.sdiff_subset z ∈ k.val ∧
        ∀ c' k', a.orbitalClass = Y.P.productClass c' k' → c' = c ∧ k' = k) ∧
    ∀ {B : Type t} (P : Y.D.UnipotentLifts B), ∃! Q : Y.SplitLifts B, Q.toUnipotentLifts = P

end Langlands.Stabilization.Geometric
