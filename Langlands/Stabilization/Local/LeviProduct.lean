import Langlands.Stabilization.Local.FiniteEpsilon
import Langlands.Stabilization.Global.PlaceTests

/-! # The compact complementary factors of a finite-place Levi summand -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Stabilization.Spectral Langlands.Stabilization.Global.HeckeData
open Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.LeviProduct

open AdelicInduction Weighted FiniteEpsilon
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  Weighted.twistedPointTotallyDisconnected

/-- Set the specified finite components equal to one and retain every other component. -/
def rest {F : Type} [Field F] [NumberField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    {V : Finset (FinitePlace F)} (s : Finset (↥V)) (x : AdelicGroupPoints F M) :
    AdelicGroupPoints F M :=
  ((finiteSetDecomposition F M (s.image (fun i => (.inr i.val : Place F)))).symm x).2.val

/-- Simultaneous compact representatives for the normalized constant terms,
with adelic realizations on every subset of the finite places. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom]
    {D : AdelicTwist F G} {E : AdelicTwist F M} {R : ProperLeviMap D E}
    {V : Finset (FinitePlace F)} (S : Family R V) (f : S.Test),
    ∃ (e : ∀ i : ↥V, rationalPoints (S.A i).levi.X.G ≃ₜ* PlaceGroupPoints F M (.inr i.val))
      (u : ∀ i : ↥V, SchwartzBruhat (rationalPoints (S.A i).levi.X.G)),
    (∀ i x, ofPlace F M (.inr i.val) (e i x) = (S.A i).levi.single x) ∧
    (∀ i, (S.A i).levi.X.tests.classOf (u i) = (S.A i).L.constant S.laws (f i).val) ∧
    (∀ (s : Finset (↥V)) (i : ↥V) a, rest s (awayPart (.inr i.val) a).val =
      rest (insert i s) (M := M) a) ∧
    ∀ (v : E.Test) (s : Finset (↥V)), ∃ w : E.Test,
      (∀ a, w.val a = (∏ i ∈ s, (u i).val ((e i).symm (atPlace F M (.inr i.val) a))) *
        v.val (rest s a)) ∧
      ∀ (K : AdelicLevels F M) (W : Finset (FinitePlace F)),
        (∀ i ∈ s, i.val ∈ W) → IsUnitOff K.L W v.val → IsUnitOff K.L W w.val

end Langlands.Stabilization.Local.LeviProduct
