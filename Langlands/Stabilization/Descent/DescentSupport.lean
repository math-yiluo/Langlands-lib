import Langlands.Stabilization.Descent.CoveringChart

/-! # First-cover support for a fixed presentation -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global Nonstandard Nonstandard.Local Endoscopy.Weighted.OrbitalGerm Filter CoveringChart
open scoped Classical Nonstandard.Local

universe u

namespace DescentSupport

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {A B : Pinned F} {T : Endoscopy.Nonstandard.Triple A B} (R : Presentation.{u} T V)

def volume : ℂ := ∏ a, (((R.D.dg a).val (R.C.reference a)).toReal : ℂ)

def form : Dist R.U.input.stable := volume R • R.U.input.lift.val.dualMap R.U.unipotent

/-- Only the tensor of the first coefficient is prescribed. -/
def FirstTensor : Prop :=
  ∃ j x, R.D.Identifies j ∧ R.C.Realizes R.D.first R.D.dg x

/-- Regular group rows with the same exponential scale for all product tests. -/
structure ChartRows (G : Germs R.D) where
  index : Tuple R.D → R.U.input.stable.Index
  scale : Tuple R.D → V → ℂˣ

namespace ChartRows

variable {R} {G : Germs R.D} (U : ChartRows R G)

def near := (boxes G).map U.index

def factor (i : Tuple R.D) (a : V) (f : ↥(tests (R.P a))) : ℂ :=
  (U.scale i a : ℂ) * (R.D.data a).left.orbital (i a) f

def Products : Prop :=
  ∀ f φ, R.C.Extends f φ → ∀ᶠ i in boxes G,
    R.U.input.stable.eval (U.index i) (R.U.stableClass φ) = ∏ a, U.factor i a (f a)

def Decomposes : Prop :=
  ∀ φ, R.U.stableClass φ ∈ vanishing R.U.input.stable U.near →
    ∃ (J : Type) (_ : Fintype J) (b : J → ℂ) (f : J → TestFamily R.P)
      (g : J → R.U.input.ordinary.Test),
      (∀ j, R.C.Extends (f j) (g j)) ∧
      ExpGerm R.P (R.C.realize (φ - ∑ j, b j • g j)) 0

/-- A single extended product modulo the group germ kernel, with prescribed
local classes modulo the stable Lie germ kernels. -/
def Represents (x : R.U.input.stable.Q) (z : ∀ a, G.space a) : Prop :=
  ∃ f φ, R.C.Extends f φ ∧ x - R.U.stableClass φ ∈
    vanishing R.U.input.stable U.near ∧
    ∀ a, ((R.D.data a).stableKernel (G.p a) (G.q a)).mkQ (f a) = z a

end ChartRows
end DescentSupport

open DescentSupport

/-- Support of the first distribution and independence of the local lifts,
before comparing the values on the two covers. -/
def DescentSupportStatement : Prop :=
  CoveringGermStatement.{u} → NonstandardGermStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A B : Pinned F} {T : Endoscopy.Nonstandard.Triple A B} {R : Presentation.{u} T V}
    {G : Germs R.D} (U : ChartRows R G), U.Products →
    (V.Nonempty → U.Decomposes → FirstTensor R →
      form R ∈ geometricAt R.U.input.stable U.near ∧
      ((form R).comp R.U.input.stable.classOf).comp R.U.input.ordinary.classOf =
        R.C.value R.D.dg) ∧
    ∀ (x : R.U.input.stable.Q) (z : ∀ a, G.space a), U.Represents x z →
      ∀ f : TestFamily R.P,
        (∀ a, ((R.D.data a).stableKernel (G.p a) (G.q a)).mkQ (f a) = z a) →
        ∀ᶠ i in boxes G,
          R.U.input.stable.eval (U.index i) x = ∏ a, U.factor i a (f a)

end Langlands.Stabilization.Descent
