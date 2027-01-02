import Langlands.Stabilization.Geometric.FiniteTensorDescent
import Langlands.Stabilization.Geometric.WeylProductLevels

/-! # Identifying the added coordinate of a flag by descent of finite tests -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

namespace Langlands.Stabilization.Geometric

open CoefficientCase CoefficientCase.IdentityAuxiliaries CoefficientSystem.Resolved.StableBlock
open CoefficientCase.StableLevel.Sources.ProductData
open GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {V V' S : Finset (Place F)} {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V} {q : FinitePlace F}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} {L : H.Sources R K}

namespace StableLeviLabel

def Presentation.ContainsFinite (a : Presentation V S) : Prop :=
  finiteHecke a.ζ (S \ V) ≤ a.Y.P.tests

def Presentation.SeparatesFinite (a : Presentation V S) : Prop :=
  ∃ h : finiteHecke a.ζ (S \ V) ≤ a.Y.P.tests, LinearIndependent ℂ (heckeOrbital a.Y.P h)

namespace OriginalTest

variable {b : StableLeviLabel.{0,0,0,0} F S} (t : b.OriginalTest V) (e : V = V')

theorem move_contains (h : t.data.ContainsFinite) : (t.move e).data.ContainsFinite := by
  subst V'
  exact h

theorem move_separates (h : t.data.SeparatesFinite) : (t.move e).data.SeparatesFinite := by
  subst V'
  exact h

theorem move_added : t.addedEquiv e t.data.added = (t.move e).data.added := by
  subst V'
  rfl

end OriginalTest
end StableLeviLabel

namespace CoefficientSystem.Resolved.StableBlock.Common

variable {U B : X.StableBlock S} {E : U.Presentations V} {N : B.Presentations V}
    (C : Common E N) (i : U.Index)

/-- The right added test map preserves finite tests and the left map is
pullback along a central projection compatible with the characters. -/
def DescendsAt : Prop :=
  (C.rightTensor i).PreservesFinite ∧ ∃ p : (C.left.tensor i).Projection,
    p.q.ProjectsCharacter (C.target.data (C.left.change.matching.index i)).ζ
      (E.data i).ζ (S \ V)

theorem extra_iff (h : C.DescendsAt i) (hl : (E.data i).ContainsFinite)
    (hr : (N.data (C.change.matching.index i)).SeparatesFinite)
    (k : (N.data (C.change.matching.index i)).Y.I.Stable) :
    Nonempty (C.ExtraTests i k) ↔ k = (N.data (C.change.matching.index i)).added := by
  refine ⟨fun ⟨t⟩ => t.identify,?_⟩
  rintro rfl
  obtain ⟨hi,hs⟩ := hr
  obtain ⟨ht,p,hp⟩ := h
  refine ⟨⟨hi,hs,Set.univ,Submodule.span_univ,?_⟩⟩
  intro g _
  let u := Submodule.inclusion hi g
  obtain ⟨f,_,hf⟩ := p.lift hp hl ((C.rightTensor i).extra u) (ht u g.property)
  refine ⟨f,?_,fun d => congrArg _ hf⟩
  rw [(C.left.tensor i).added_eq,hf]
  exact (C.rightTensor i).added_eq u

end CoefficientSystem.Resolved.StableBlock.Common

namespace CoefficientCase.Enlargement.ProperLift

variable {Y : A.Enlargement S} {E : AuxiliaryTransfer Y.D}
    {W : CoefficientFamilies.{0,0,0,0} E.basis} (D : ProperLift Y E W)
    {b : E.character.Part S} (hb : E.character.IsUnipotentPart S b)

theorem containsFinite (i : (auxiliaryCase E W).StableIndices b) (f : A.T.space) :
    (D.originalTest hb i f).data.ContainsFinite := by
  cases D with
  | level d => exact d.inclusion

end CoefficientCase.Enlargement.ProperLift

namespace CoefficientCase.StableLevel.Sources.ProductLift

variable {B : R.Sources} {z : R.Position} (T : B.ProductLift z) (P : B.ProductData X z)

theorem containsFinite (m : (R.X.atLevi z.1).Measures)
    (hi : LinearIndependent ℂ (heckeOrbital (R.X.atLevi z.1).P m.inclusion)) (i : P.block.Index) :
    ((rowPresentations (T.rows P m hi)).data i).ContainsFinite := by
  apply StableLeviLabel.OriginalTest.move_contains
  cases T with
  | direct hs => exact m.inclusion
  | proper D =>
    change (((P.properRows D m hi).family 0).test i).data.ContainsFinite
    rw [P.proper_test]
    exact D.containsFinite P.identity i 0

end CoefficientCase.StableLevel.Sources.ProductLift

namespace CoefficientCase.IdentityAuxiliaries.Sources

variable (ht : H.TestLaws R K) (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)
    {U : UnramifiedLeviSystem.{0,0,0}} (a : U.StableEntry)

/-- Check the principal comparison at the actual projected index in its
native Levi presentation. -/
def ProjectedCoordinate (q : FinitePlace F) :
    ∀ (z : H.FlagPosition R K) (h : FlagData X z), (flagBlock z h).Index → Prop
  | .inl ⟨e,i⟩, h, j =>
    (K e).Coordinate q a i (h.added (StableLevel.tensor_at (ht.stable e) i) j)
  | .inr i, h, j => R.Coordinate q a i (h.1.added (StableLevel.tensor_at (hs h.2) i) j)

theorem flagCoordinate_iff (z : H.FlagPosition R K) (h : FlagData X z) (j : (flagBlock z h).Index)
    (r : ((presentations ht hs z h).data j).Y.I.Stable → Prop)
    (hr : ∀ k, r k ↔ k = ((presentations ht hs z h).data j).added) :
    FlagCoordinate ht hs q a z h j r ↔ ProjectedCoordinate ht hs a q z h j := by
  rcases z with ⟨e,i⟩ | i
  · let t := ((K e).X.atLevi i).originalTest h.rows (StableLevel.tensor_at (ht.stable e) i)
      h.quasi ((K e).partAt_unipotent i) j 0
    let d := (K e).places_at i
    have he (k) : r (t.addedEquiv d k) ↔ k = t.data.added :=
      (hr _).trans (by
        rw [← (t.addedEquiv d).injective.eq_iff,t.move_added]
        exact Iff.rfl)
    constructor
    · rintro ⟨k,hk,hv⟩
      rw [(he k).mp hv] at hk
      exact hk
    · exact fun hc => ⟨t.data.added,hc,(he _).mpr rfl⟩
  · let t := (R.X.atLevi i).originalTest h.1.rows (StableLevel.tensor_at (hs h.2) i)
      h.1.quasi (R.partAt_unipotent i) j 0
    let d := R.places_at i
    have he (k) : r (t.addedEquiv d k) ↔ k = t.data.added :=
      (hr _).trans (by
        rw [← (t.addedEquiv d).injective.eq_iff,t.move_added]
        exact Iff.rfl)
    constructor
    · rintro ⟨k,hk,hv⟩
      rw [(he k).mp hv] at hk
      exact hk
    · exact fun hc => ⟨t.data.added,hc,(he _).mpr rfl⟩

theorem separates (D : X.RawFamilies) (hc : ConjugacyMeasureStatement.{0})
    (hm : R.Members X) (hk : ∀ e, (K e).Members X)
    (m : ∀ i, (R.X.atLevi i).Measures) (n : ∀ e i, ((K e).X.atLevi i).Measures)
    (z : H.FlagPosition R K) (h : FlagData X z) (j : (flagBlock z h).Index) :
    ((presentations ht hs z h).data j).SeparatesFinite := by
  rcases z with ⟨e,i⟩ | i
  · apply StableLeviLabel.OriginalTest.move_separates
    exact ⟨(n e i).inclusion,(n e i).independent D ((hk e).groupAt i) hc⟩
  · apply StableLeviLabel.OriginalTest.move_separates
    exact ⟨(m i).inclusion,(m i).independent D (hm.groupAt i) hc⟩

end CoefficientCase.IdentityAuxiliaries.Sources

namespace CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels.Changes

open IdentityAuxiliaries.Sources

variable {Y : R.LeviLists} {G : Y.Original} {C : G.Comparison q (H.FlagPosition R K)}
    {N : C.Normalization} {J : Fibres (C := C) L X} {D : ProductLevels N J}
    {ht : H.TestLaws R K} {hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs}
    (Z : D.Changes ht hs)

theorem flagComparison_iff (hk : ∀ e, (K e).Members X)
    (n : ∀ e i, ((K e).X.atLevi i).Measures) (z : C.family.GroupPositions)
    (i : (product N J (reference (C := C) z.1.1)).block.Index)
    (a : (C.row z.1.1).U.StableEntry) (h : (Z.group z).DescendsAt i) :
    Z.pullbacks.FlagComparison z i a ↔ ProjectedCoordinate ht hs a q (N.positions.group z)
      (J.atFlag N z) ((Z.group z).change.matching.index i) := by
  apply flagCoordinate_iff
  apply (Z.group z).extra_iff i h
  · exact (D.lift _).containsFinite _ _ _ i
  · exact separates ht hs D.families D.measure D.members hk D.levels.measures n _ _ _

end CoefficientCase.StableLevel.LeviLists.Original.Comparison.Normalization.ProductLevels.Changes
end Langlands.Stabilization.Geometric
