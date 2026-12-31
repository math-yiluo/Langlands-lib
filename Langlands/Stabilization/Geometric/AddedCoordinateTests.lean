import Langlands.Stabilization.Geometric.ArithmeticFlagProjection
import Langlands.Stabilization.Geometric.GlobalWeylBlocks

/-! # Identifying added coordinates through a common presentation -/

noncomputable section
open Langlands.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

namespace Langlands.Stabilization.Geometric

open CoefficientCase PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V V' S : Finset (Place F)}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace StableLeviLabel.Presentation

variable (a : Presentation V S)

/-- Equality on any spanning family of finite Hecke tests determines the
projected added index in the full bounded extended endoscopic index type.
The original index is supplied by the presentation. -/
theorem determine (k : a.Y.I.Stable) (h : finiteHecke a.ζ (S \ V) ≤ a.Y.P.tests)
    (hi : LinearIndependent ℂ (heckeOrbital a.Y.P h))
    {s : Set (finiteHecke a.ζ (S \ V))} (hs : Submodule.span ℂ s = ⊤)
    (he : ∀ g ∈ s, a.Y.I.stableOrbital k (Submodule.inclusion h g) =
      a.Y.I.stableOrbital a.added (Submodule.inclusion h g)) : k = a.added := by
  apply a.rows.transferRow_injective a.original.val
  apply hi
  apply LinearMap.ext_on hs
  intro g hg
  have ht := he g hg
  rw [a.Y.I.transfer_law,a.Y.I.transfer_law] at ht
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul]
  exact ht

end StableLeviLabel.Presentation

namespace CoefficientSystem.Resolved.StableBlock.Common

variable {U B : X.StableBlock S} {A : U.Presentations V} {E : B.Presentations V}
    (C : Common A E) (i : U.Index)

def rightTensor : (E.data (C.change.matching.index i)).TensorChange
    (C.target.data (C.left.change.matching.index i)) := by
  rw [← C.index i]
  exact C.right.tensor _

/-- At the added places compare a proposed index to the reference coordinate.
The lifts agree under every bounded extended endoscopic orbital form of the
common presentation, including indices outside `I.stableClasses`. -/
structure ExtraTests (k : (E.data (C.change.matching.index i)).Y.I.Stable) where
  inclusion : finiteHecke (E.data (C.change.matching.index i)).ζ (S \ V) ≤
    (E.data (C.change.matching.index i)).Y.P.tests
  independent : LinearIndependent ℂ (heckeOrbital _ inclusion)
  tests : Set (finiteHecke (E.data (C.change.matching.index i)).ζ (S \ V))
  span : Submodule.span ℂ tests = ⊤
  lift : ∀ g ∈ tests, ∃ f : (A.data i).Y.P.tests,
    (E.data (C.change.matching.index i)).Y.I.stableOrbital k (Submodule.inclusion inclusion g) =
      (A.data i).Y.I.stableOrbital (A.data i).added f ∧
    ∀ d, (C.target.data (C.left.change.matching.index i)).Y.I.stableOrbital d
      ((C.left.tensor i).extra f) = (C.target.data (C.left.change.matching.index i)).Y.I.stableOrbital d
      ((C.rightTensor i).extra (Submodule.inclusion inclusion g))

variable {C i}

theorem ExtraTests.identify {k : (E.data (C.change.matching.index i)).Y.I.Stable}
    (t : C.ExtraTests i k) : k = (E.data (C.change.matching.index i)).added := by
  apply StableLeviLabel.Presentation.determine _ k t.inclusion t.independent t.span
  intro g hg
  obtain ⟨f,hf,hg'⟩ := t.lift g hg
  exact hf.trans (((C.left.tensor i).added_eq f).trans
    ((hg' _).trans ((C.rightTensor i).added_eq _).symm))

theorem at_added {p : (E.data (C.change.matching.index i)).Y.I.Stable → Prop}
    (h : ∃ k, Nonempty (C.ExtraTests i k) ∧ p k) :
    p (E.data (C.change.matching.index i)).added := by
  obtain ⟨k,⟨t⟩,hk⟩ := h
  exact t.identify ▸ hk

end CoefficientSystem.Resolved.StableBlock.Common

namespace StableLeviLabel.OriginalTest

variable {a : StableLeviLabel.{0,0,0,0} F S} (s : a.OriginalTest V)

def movePredicate (e : V = V') (p : s.data.Y.I.Stable → Prop) :
    (s.move e).data.Y.I.Stable → Prop := by subst V'; exact p

theorem movePredicate_added (e : V = V') (p : s.data.Y.I.Stable → Prop) :
    s.movePredicate e p (s.move e).data.added ↔ p s.data.added := by subst V'; rfl

end StableLeviLabel.OriginalTest

namespace CoefficientCase.IdentityAuxiliaries.Sources

variable {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} (ht : H.TestLaws R K)
    (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)
    (q : FinitePlace F) {U : UnramifiedLeviSystem.{0,0,0}} (a : U.StableEntry)

/-- Test the prescribed arithmetic entry on a variable added coordinate in
the original-level presentation of a flag. -/
def FlagEntry : ∀ (z : H.FlagPosition R K) (h : FlagData X z) (j : (flagBlock z h).Index),
    ((presentations ht hs z h).data j).Y.I.Stable → Prop
  | .inl ⟨e,i⟩, h, j => by
    let t := ((K e).X.atLevi i).originalTest h.rows (StableLevel.tensor_at (ht.stable e) i)
      h.quasi ((K e).partAt_unipotent i) j 0
    let u : t.data.Y.I.Stable → Prop := (K e).AtAdded q a i
    exact t.movePredicate ((K e).places_at i) u
  | .inr i, h, j => by
    let t := (R.X.atLevi i).originalTest h.1.rows (StableLevel.tensor_at (hs h.2) i)
      h.1.quasi (R.partAt_unipotent i) j 0
    let u : t.data.Y.I.Stable → Prop := R.AtAdded q a i
    exact t.movePredicate (R.places_at i) u

theorem flagEntry_added (z : H.FlagPosition R K) (h : FlagData X z) (j : (flagBlock z h).Index) :
    FlagEntry ht hs q a z h j ((presentations ht hs z h).data j).added ↔ ProjectedFlag ht hs q a z h j := by
  rcases z with ⟨e,i⟩ | i
  · let t := ((K e).X.atLevi i).originalTest h.rows (StableLevel.tensor_at (ht.stable e) i)
        h.quasi ((K e).partAt_unipotent i) j 0
    exact t.movePredicate_added ((K e).places_at i) ((K e).AtAdded q a i)
  · let t := (R.X.atLevi i).originalTest h.1.rows (StableLevel.tensor_at (hs h.2) i)
        h.1.quasi (R.partAt_unipotent i) j 0
    exact t.movePredicate_added (R.places_at i) (R.AtAdded q a i)

end CoefficientCase.IdentityAuxiliaries.Sources
end Langlands.Stabilization.Geometric
