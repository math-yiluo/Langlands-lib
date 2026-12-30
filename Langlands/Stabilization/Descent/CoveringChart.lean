import Langlands.Stabilization.Descent.CoveringGerm
import Langlands.Stabilization.Descent.NonstandardProductTransfer

/-! # Regular rows for the product of stable orbital germs in MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Nonstandard Nonstandard.Local Endoscopy.Weighted.OrbitalGerm Filter
open scoped Classical _root_.Topology Nonstandard.Local

universe u

namespace CoveringChart

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {P Q : Pins V} {D : Nonstandard.Comparison P Q} (G : Germs D)

abbrev Tuple (D : Nonstandard.Comparison P Q) := ∀ a, (D.data a).left.Index

def Small (a : V) (S : Set (D.data a).left.Index) : Prop :=
  ∀ᶠ c in 𝓝 (0 : ℝ), ∀ i : Row (D.triple a) (D.dg a) (D.dh a),
    i.AtValue (G.p a) (G.q a) c → i ∈ S

/-- The parameters may approach zero independently at the different places. -/
def boxes : Filter (Tuple D) where
  sets := {s | ∃ S : ∀ a, Set (D.data a).left.Index, (∀ a, Small G a (S a)) ∧
    ∀ i : Tuple D, (∀ a, i a ∈ S a) → i ∈ s}
  univ_sets := ⟨fun _ => Set.univ, fun _ => Eventually.of_forall fun _ _ _ => trivial,
    fun _ _ => trivial⟩
  sets_of_superset := by
    rintro _ _ ⟨S,hS,h⟩ hst
    exact ⟨S,hS,fun i hi => hst (h i hi)⟩
  inter_sets := by
    rintro _ _ ⟨S,hS,h⟩ ⟨T,hT,k⟩
    refine ⟨fun a => S a ∩ T a, fun a => ?_,
      fun i hi => ⟨h i fun a => (hi a).1, k i fun a => (hi a).2⟩⟩
    exact ((hS a).and (hT a)).mono fun c hc i e => ⟨hc.1 i e,hc.2 i e⟩

variable {M : Presentations.{u}} {r : M.Row V}

/-- The stable group row attached to a tuple and the local changes of
measure. No injectivity of the assignment of group rows is required. -/
structure Coordinates (r : M.Row V) where
  germs : Germs r.model.D
  index : Tuple r.model.D → r.model.U.input.stable.Index
  scale : Tuple r.model.D → V → ℂˣ

namespace Coordinates

variable (T : Coordinates r)

def near := (boxes T.germs).map T.index

def factor (i : Tuple r.model.D) (a : V) (f : ↥(tests (r.model.P a))) : ℂ :=
  (T.scale i a : ℂ) * (r.model.D.data a).left.orbital (i a) f

/-- Exponential comparison on single extended products. -/
def Products : Prop :=
  ∀ f φ, r.model.C.Extends f φ → ∀ᶠ i in boxes T.germs,
    r.model.U.input.stable.eval (T.index i) (r.model.U.stableClass φ) =
      ∏ a, T.factor i a (f a)

/-- Finite decomposition of tests with zero stable group germ, before
any assertion about the orbital integrals of the terms. -/
def Decomposes : Prop :=
  ∀ φ, r.model.U.stableClass φ ∈ vanishing r.model.U.input.stable T.near →
    ∃ (J : Type) (_ : Fintype J) (b : J → ℂ) (f : J → TestFamily r.model.P)
      (g : J → r.model.U.input.ordinary.Test),
      (∀ j, r.model.C.Extends (f j) (g j)) ∧
      ExpGerm r.model.P (r.model.C.realize (φ - ∑ j, b j • g j)) 0

/-- The group germ agrees with the class of a product extension having
the indicated local stable Lie germs. -/
def Represents (x : r.model.U.input.stable.Q) (z : ∀ a, T.germs.space a) : Prop :=
  ∃ f φ, r.model.C.Extends f φ ∧ x - r.model.U.stableClass φ ∈
    vanishing r.model.U.input.stable T.near ∧
    ∀ a, ((r.model.D.data a).stableKernel (T.germs.p a) (T.germs.q a)).mkQ (f a) = z a

end Coordinates
end CoveringChart

open CoveringChart

/-- Compare finite sums and change the local representatives independently. -/
def CoveringChartStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {M : Presentations.{u}} {r : M.Row V} (T : Coordinates r), T.Products →
    (V.Nonempty → T.Decomposes → CoveringGerm.Expands r T.near) ∧
    ∀ (x : r.model.U.input.stable.Q) (z : ∀ a, T.germs.space a), T.Represents x z →
      ∀ f : TestFamily r.model.P,
        (∀ a, ((r.model.D.data a).stableKernel (T.germs.p a) (T.germs.q a)).mkQ (f a) = z a) →
        ∀ᶠ i in boxes T.germs,
          r.model.U.input.stable.eval (T.index i) x = ∏ a, T.factor i a (f a)

end Langlands.Stabilization.Descent
