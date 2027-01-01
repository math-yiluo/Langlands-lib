import Langlands.Stabilization.Geometric.UnipotentLinearSelections
import Langlands.Stabilization.Geometric.UnipotentWeylDescents

/-! # Stable pullback after transfer to a proper auxiliary group -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global Langlands.Endoscopy.SimultaneousTransfer
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)] {V S : Finset (Place F)}
    {Y : Type} [AddCommGroup Y] [Module ℂ Y] {J : Submodule ℂ Y}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}

namespace StableLeviLabel.OriginalTest

variable {a : StableLeviLabel.{0,0,0,0} F S} {t : Y → a.OriginalTest V}

/-- A family on a fixed presentation with specified errors killed in the
stable quotient of its original test space. -/
def StableFamily (J : Submodule ℂ Y) (t : Y → a.OriginalTest V) : Prop :=
  ∃ (p : Presentation V S) (h : p.label = a) (l : Y →ₗ[ℂ] p.T.space),
    (∀ y, t y = ⟨p,h,l y⟩) ∧ J ≤ p.D.stablyNull.comap l

theorem StableFamily.move (h : StableFamily J t) {V' : Finset (Place F)} (e : V = V') :
    StableFamily J (fun y => (t y).move e) := by
  subst V'
  exact h

theorem StableFamily.pull (h : StableFamily J t) {p u : Presentation V S}
    (E : p.TensorChange u) (ht : ∀ y, (t y).data = p) :
    ∃ l : Y →ₗ[ℂ] u.T.space, J ≤ u.D.stablyNull.comap l ∧ ∀ y, l y =
      (show (t y).data.TensorChange u from (ht y).symm ▸ E).old.test (t y).test := by
  obtain ⟨p',e,l,he,hJ⟩ := h
  have hp : p' = p := by simpa only [he] using ht 0
  subst p'
  have eq := funext he
  subst t
  exact ⟨E.old.test.toLinearMap.comp l, fun _ hy => (E.old.null _).mpr (hJ hy),fun _ => rfl⟩

end StableLeviLabel.OriginalTest

namespace CoefficientSystem.Resolved.StableBlock.Common

open GeometricTests RegularOrbit StableLeviLabel.OriginalTest

variable {U B : X.StableBlock S} {A : U.Presentations V} {E : B.Presentations V}
    (C : Common A E) (i : U.Index)

local notation "Ω" => C.target.data (C.left.change.matching.index i)

theorem stable_right (t : Y → (B.label (C.change.matching.index i)).OriginalTest V)
    (ht : ∀ y, (t y).data = E.data (C.change.matching.index i)) (h : StableFamily J t) :
    ∃ l : Y →ₗ[ℂ] (Ω).T.space, J ≤ (Ω).D.stablyNull.comap l ∧
      ∀ y, l y = (C.pullRight i (t y) (ht y)).old.test (t y).test := by
  let T' : (E.data (C.change.matching.index i)).TensorChange (Ω) := by
    rw [← C.index i]
    exact C.right.tensor _
  obtain ⟨l,hl,he⟩ := h.pull T' ht
  refine ⟨l,hl,fun y => ?_⟩
  rw [he,pull_cast T' (ht y)]
  rfl

variable {G : Setting F} {Z : GlobalCentralTorus G.G} {ξ : Z.Character}
    {T : GeometricTests ξ V} {D : DistributionBasis ξ V T} {c : ProperClass G V}
    (R : RealizedTransfer D c)
    (s : T.space → (U.label i).OriginalTest V)
    (t : R.tests.space → (B.label (C.change.matching.index i)).OriginalTest V)
    (hs : ∀ f, (s f).data = A.data i) (ht : ∀ g, (t g).data = E.data (C.change.matching.index i))

/-- The right family is tested on the target tensor itself. The matching
section need not select that representative. -/
theorem descent_of_transfer (st : StableFamily R.basis.stablyNull t)
    {L : T.space →ₗ[ℂ] R.tests.space} (hL : ∀ f, R.Match f (L f))
    (H : R.data.matrix.LocalTransfer) (onto : Function.Surjective R.src)
    (N : (Ω).D.RegularNormalization) (P : HaarFamily (Ω).Z V) (hw : P.OnLifts N)
    (K : ArchCompact (Ω).Z V) (frame : V → HaarFrame.{0}) (hζ : (Ω).ζ.IsUnitary)
    (Q : Set ((Ω).ζ.RegularStableClass V)) (dense : ∀ δ ∉ Q, Nonempty ((Ω).D.Approximation Q δ))
    (test : ∀ δ ∈ Q, ∀ (x : ∀ j : ↥(blocks V), R.setup.source.Local j)
      (y : ∀ j : ↥(blocks V), R.setup.target.Local j),
      (∀ j : ↥(blocks V), R.data.matrix.family.MatchesLocal j (x j) (y j)) →
      let f := R.src (PiTensorProduct.tprod ℂ x)
      let g := R.tgt (PiTensorProduct.tprod ℂ y)
      (C.pullRight i (t g) (ht g)).old.test (t g).test -
        (C.pullLeft i (s f) (hs f)).old.test (s f).test ∈ P.descentSpan K frame hζ N δ) :
    C.Descent i s (fun f => t (L f)) hs (fun f => ht (L f)) := by
  obtain ⟨l,hl,he⟩ := C.stable_right i t ht st
  refine DistributionBasis.ByDescent.of_transfer (K := K) (frame := frame) (hζ := hζ)
    R hw dense H onto hL l (fun f => (C.pullLeft i (s f) (hs f)).old.test (s f).test) hl ?_ ?_
  · intro f
    rw [he]
    rfl
  · intro δ hδ x y h
    rw [he]
    exact test δ hδ x y h

end CoefficientSystem.Resolved.StableBlock.Common

namespace CoefficientCase.IdentityAuxiliaries.LinearTests

open Sources

variable {A : CoefficientCase.{0,0,0,0} F} {p : A.ζ.Part A.V}
    {H : A.IdentityAuxiliaries p} {R : StableLevel A p S}
    {K : ∀ e, StableLevel (H.aux e) (H.q e) S} (L : H.LinearTests R K)
    (ht : H.TestLaws R K) (hs : A.G.toMultipleGroup.IsQuasiSplit → R.StabilityInputs)
    (e : A.C.proper.reps.Index) (j : WithTop (K e).L.Index)

variable (h : FlagData X (.inl ⟨e,j⟩ : H.FlagPosition R K))
    (i : (flagBlock (.inl ⟨e,j⟩ : H.FlagPosition R K) h).Index)

def properTest (g : (A.C.proper.aux e).tests.space) :
    ((flagBlock (.inl ⟨e,j⟩ : H.FlagPosition R K) h).label i).OriginalTest A.V :=
  StableLeviLabel.OriginalTest.move ((K e).places_at j)
    (((K e).X.atLevi j).originalTest h.rows (StableLevel.tensor_at (ht.stable e) j)
      h.quasi ((K e).partAt_unipotent j) i ((L.aux e).atLevi j g))

theorem properTest_data (g : (A.C.proper.aux e).tests.space) :
    (L.properTest ht e j h i g).data = (presentations ht hs (.inl ⟨e,j⟩) h).data i := by
  rw [properTest,presentations]
  apply StableLeviLabel.OriginalTest.move_data
  rfl

theorem properTest_stable (hl : (L.aux e).Preserves) :
    StableLeviLabel.OriginalTest.StableFamily (A.C.proper.aux e).basis.stablyNull
      (L.properTest ht e j h i) := by
  unfold properTest
  apply StableLeviLabel.OriginalTest.StableFamily.move
  exact ⟨((K e).X.atLevi j).present h.rows (StableLevel.tensor_at (ht.stable e) j)
    h.quasi ((K e).partAt_unipotent j) i,rfl,(L.aux e).atLevi j,fun _ => rfl,hl j⟩

theorem flagTest_proper (f : A.T.space) :
    flagTest (L.matched f) ht hs (.inl ⟨e,j⟩) h i = L.properTest ht e j h i (L.transfer e f) := by
  simp only [flagTest,matched,StableLevel.Restriction.testAt,properTest]

end CoefficientCase.IdentityAuxiliaries.LinearTests
end Langlands.Stabilization.Geometric
