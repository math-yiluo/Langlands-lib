import Langlands.Stabilization.Descent.CoveringExpansion
import Langlands.Stabilization.Descent.NonstandardProductTransfer

/-! # Local orbital comparison from composite matching rows -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Nonstandard Nonstandard.Local Endoscopy.SimultaneousTransfer Filter
open scoped Classical _root_.Topology Nonstandard.Local

namespace CoveringOrbital

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {P Q : Pins V} {D : Nonstandard.Comparison P Q} {G : Germs D}
  {B : G.BranchSum}

/-- A direct matching on the second side and composite matchings on
the first side, with a common family of regular rows. -/
structure Diagram (B : G.BranchSum) (a : V) where
  stages : Matching.SumData.{0,0,0} (B.R a).aux (D.data a).left
  ambient : Matching (B.R a).aux (D.data a).right
  branch : stages.Y ≃ (B.R a).Y
  factor : stages.Y → DescentGerm.{0}
  I : Type
  near : Filter I
  row : I → CoveringExpansion.Row stages ambient factor

namespace Diagram

variable {a : V} (E : Diagram B a)

/-- Transfer factor and descent hypotheses for one place. -/
def Expansion (N : B.Factors) : Prop :=
  (∀ y, (E.factor y).Law (B.delta a (E.branch y))) ∧
  (∀ y, ∀ᶠ x in (E.factor y).l, (E.factor y).b ((E.factor y).Y x) = 0) ∧
  (∀ y, (E.stages.scalar y : ℂ) = N.coefficient a (E.branch y)) ∧
  E.stages.Descent ∧ CoveringExpansion.Controlled E.near E.row ∧
  ∀ᶠ i in E.near, (E.row i).Coordinates (fun y => N.index a (E.branch y))

/-- The two indices come from the same measured row. Every sufficiently
small row can be lifted inside any given set of the common filter. -/
def Covers : Prop :=
  (∀ᶠ i in E.near, (E.row i).parent.val = (E.row i).child.val) ∧
  ∀ S ∈ E.near, ∀ᶠ c in 𝓝 (0 : ℝ),
    ∀ j : Row (D.triple a) (D.dg a) (D.dh a), j.AtValue (G.p a) (G.q a) c →
      ∃ i ∈ S, (E.row i).child.val = j

/-- Composite matches of a descended test give its branch class. The
second test represents direct transfer on the regular rows. -/
def TestsMatch (N : B.Factors) : Prop :=
  (∀ y (x : (B.R a).aux.Test) (g : ↥(tests (P a))),
    (∀ j : (E.stages.localRows y).regular, (D.data a).left.orbital j.val g =
      (E.stages.localRows y).row j (E.stages.down y x)) →
    ((D.data a).stableKernel (G.p a) (G.q a)).mkQ g =
      (B.R a).transfer (E.branch y) ((B.R a).aux.classOf x)) ∧
  (∀ x : (B.R a).aux.Test, ∀ᶠ i in E.near,
    (D.data a).right.orbital (E.row i).parent.val (N.second a ((B.R a).aux.classOf x)) =
      E.ambient.row (E.row i).parent x) ∧
  ∀ z, (D.data a).MatchesNear (G.p a) (G.q a) (N.first a z) (N.second a z)

end Diagram
end CoveringOrbital

/-- Obtain the common weighted sum appearing in the product formula
from direct and composite matching and the two coefficient expansions. -/
def CoveringOrbitalStatement : Prop :=
  CoveringExpansionStatement → DescentGermStatement.{0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {P Q : Pins V} {D : Nonstandard.Comparison P Q} {G : Germs D}
    {B : G.BranchSum} (N : B.Factors),
    (∀ a, ∃ E : CoveringOrbital.Diagram B a, E.Expansion N ∧ E.Covers ∧ E.TestsMatch N) →
      N.Orbital

end Langlands.Stabilization.Descent
