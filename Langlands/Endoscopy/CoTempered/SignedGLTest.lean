import Langlands.Endoscopy.Classification.LeviSignedTrace
import Langlands.BaseChange.SplitPlace
import Langlands.HarmonicAnalysis.SchwartzBruhatPiTensor

/-! # A common pure tensor test for the signed GL traces -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification HarmonicAnalysis BaseChange Tempered
open scoped Classical
universe u v w i g r o a

namespace SignedGLTest
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {p : B.Presentation x}
    {L : B.GeneralLinear} (U : L.Twists p)

/-- A single test function for each label, shared among all its occurrences. -/
abbrev Tests (L : B.GeneralLinear) := ∀ b, SchwartzBruhat (L.points b)

/-- The tensor uses the indexing and measures of the original presentation. -/
def tensor (p : B.Presentation x) (f : Tests L) : SchwartzBruhat (L.tuples p) :=
  SchwartzBruhat.piTensor fun j => f (p.gl j)

/-- The sign from a single flip of an eigenline of eigenvalue `z`. -/
def sign (z : ℂ) (e : ZMod 2) : ℂ := if e = 0 then 1 else z

/-- A cycle of length `m + 1` contributes one trace on one block.
The total flip selects the ordinary or twisted character. -/
def single (f : Tests L) (b : B.C.Block) (m : ℕ) (e : ZMod 2) : ℂ :=
  let μ := (L.group (B.C.dim b)).haar
  twistedDistribution μ (L.factor b).representation (L.rep b).property
    (if e = 0 then 1 else (U.T b).toLinearMap)
    (convolutionProduct μ (fun _ : Fin (m + 1) => f b))

end SignedGLTest

open SignedGLTest

set_option maxHeartbeats 1600000 in
/-- One test works for all the signed permutations of the presentation.
The cycle comparison holds for any regrouping with the stated label and parity laws. -/
def SignedGLTestStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {R : D.Operators} {x : Key K} {p : B.Presentation x} (F : R.LeviFactors p)
    (U : R.linear.Twists p), R.SignedLifts p U →
    (∀ j, Function.Involutive (U.θ (p.gl j))) →
    ∃ (f : Tests R.linear) (z : B.C.Block → ℂ),
      (∀ j, z (p.gl j) * z (p.gl j) = 1 ∧
        (∀ y, f (p.gl j) (U.θ (p.gl j) y) = f (p.gl j) y) ∧
        ∀ m e, single U f (p.gl j) m e = sign (z (p.gl j)) e) ∧
      ∀ w : p.Weyl, F.glTrace U w (tensor p f) ≠ 0 ∧
        F.glTrace U w (tensor p f) = ∏ j, sign (z (p.gl j)) (w.flip j) ∧
        ∀ C : CycleCoordinates (Fin p.t),
          (∀ j k, p.gl (C.pos ⟨j,k⟩) = p.gl (C.pos ⟨j,0⟩)) →
          (∀ j, C.sign j = ∑ k, w.flip (C.pos ⟨j,k⟩)) →
          F.glTrace U w (tensor p f) =
            ∏ j, single U f (p.gl (C.pos ⟨j,0⟩)) (C.m j) (C.sign j)

end Langlands.Endoscopy.CoTempered
