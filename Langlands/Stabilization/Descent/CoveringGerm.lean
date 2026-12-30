import Langlands.Stabilization.Descent.CoveringSpecialization

/-! # Stable germ support from the nilpotent tensor in MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Nonstandard Nonstandard.Local Endoscopy.Weighted.OrbitalGerm Filter
open scoped Classical _root_.Topology Nonstandard.Local

universe u

namespace CoveringGerm

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {P Q : Pins V} (D : Nonstandard.Comparison P Q)

/-- A set of local rows containing every row at sufficiently small values
of a common parameter. -/
def NearZero (a : V) (S : Set (D.data a).left.Index) : Prop :=
  ∃ p q, CommonParameter (D.triple a) (D.dg a) (D.dh a) p q ∧
    ∀ᶠ c in 𝓝 (0 : ℝ), ∀ ι : Row (D.triple a) (D.dg a) (D.dh a), ι.AtValue p q c → ι ∈ S

/-- A finite sum of products of orbital forms vanishes on a product
of regular sets approaching the nilpotent cone. -/
def ZeroRows {J : Type} [Fintype J] (b : J → ℂ) (f : J → TestFamily P) : Prop :=
  ∃ S : ∀ a, Set (D.data a).left.Index, (∀ a, NearZero D a (S a)) ∧
    ∀ ι : ∀ a, (D.data a).left.Index, (∀ a, ι a ∈ S a) →
      ∑ j, b j * ∏ a, (D.data a).left.orbital (ι a) (f j a) = 0

variable {M : Presentations.{u}} (r : M.Row V)

/-- Test-side hypothesis on the passage from stable group orbital germs to
Lie orbital germs. The expansion can depend on the raw test. -/
def Expands (L : Filter r.model.U.input.stable.Index) : Prop :=
  ∀ φ : r.model.U.input.ordinary.Test,
    r.model.U.input.stable.classOf (r.model.U.input.ordinary.classOf φ) ∈
      vanishing r.model.U.input.stable L →
    ∃ (J : Type) (_ : Fintype J) (b : J → ℂ) (f : J → TestFamily r.model.P)
      (g : J → r.model.U.input.ordinary.Test),
      (∀ j, r.model.C.Extends (f j) (g j)) ∧
      ExpGerm r.model.P (r.model.C.realize (φ - ∑ j, b j • g j)) 0 ∧
      ZeroRows r.model.D b f

/-- The stable evaluation in the Haar coordinates of the first chart. -/
def form : Dist r.model.U.input.stable :=
  CoveringSpecialization.volume r • r.model.U.input.lift.val.dualMap r.model.U.unipotent

end CoveringGerm

/-- Nilpotent tensor support and its use in the first two assertions of
`DescentIndividual.Product.Laws` in the strict range of VI.5.6. -/
def CoveringGermStatement : Prop :=
  NonstandardGermStatement →
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {P Q : Pins V} (D : Nonstandard.Comparison P Q) (j : D.Maps),
    D.LocalConditions → D.Identifies j →
    ∀ {J : Type} [Fintype J] (b : J → ℂ) (f : J → TestFamily P),
      CoveringGerm.ZeroRows D b f → ∀ x : NilTensor D.first,
        ∑ k, b k * productEvaluation (spaces D.first) (nilSpaces D.first) (f k) x = 0) ∧
  ∀ (M : Presentations.{u}) (n : ℕ), M.Below n →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (r : M.Row V),
      inductionBound r.T < n → ∀ L, CoveringGerm.Expands r L →
        CoveringGerm.form r ∈ geometricAt r.model.U.input.stable L ∧
        ((CoveringGerm.form r).comp r.model.U.input.stable.classOf).comp
          r.model.U.input.ordinary.classOf = r.model.C.value r.model.D.dg

end Langlands.Stabilization.Descent
