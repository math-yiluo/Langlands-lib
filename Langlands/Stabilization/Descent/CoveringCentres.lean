import Langlands.Global.AdelicGroupLocalPoints
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Central Lie measures in the covering calculation of MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global MeasureTheory
open scoped Classical ENNReal

namespace CoveringCentres

/-- Additive coordinates of a semilocal Lie algebra. -/
structure Space where
  E : Type
  [add : AddCommGroup E]
  [top : TopologicalSpace E]
  [t2 : T2Space E]
  [group : IsTopologicalAddGroup E]
  [lc : LocallyCompactSpace E]
  [count : SecondCountableTopology E]
  [meas : MeasurableSpace E]
  [borel : BorelSpace E]

attribute [instance] Space.add Space.top Space.t2 Space.group Space.lc Space.count Space.meas Space.borel

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

abbrev Outside (V : Finset (Place F)) := {v : Place F // v ∉ V}

/-- Data entering the finite-set Tamagawa measure of VII.4.1(2).
The reference Haar is the one from the chosen top form. -/
structure Centre (V : Finset (Place F)) extends Space where
  form : Measure E
  [haar : form.IsAddHaarMeasure]
  leading : ℝ
  localL : Outside V → ℝ
  countPoints : Outside V → ℕ
  lattice : Outside V → ℝ
  outside : ℝ
  converges : HasProd (fun v => localL v * (countPoints v : ℝ) * lattice v) outside
  positive : 0 < leading ∧ 0 < outside

attribute [instance] Centre.haar

def Centre.scale (Z : Centre V) : ℝ := Z.leading⁻¹ * Z.outside

def Centre.μ (Z : Centre V) : Measure Z.E := ENNReal.ofReal Z.scale • Z.form

/-- The two decompositions of the Cartan in VII.5.2(1), written on
semilocal Lie algebras. `A` and `B` are the Cartans of the derived covers. -/
structure Diagram (V : Finset (Place F)) where
  G : Centre V
  H : Centre V
  J : Centre V
  A : Space
  B : Space
  torus : ((G.E × H.E) × A.E) ≃ₜ+ (J.E × B.E)
  derived : A.E ≃ₜ+ B.E
  square : ∀ a, torus (0, a) = (0, derived a)

namespace Diagram

variable (D : Diagram V)

def project (z : D.G.E × D.H.E) : D.J.E := (D.torus (z, 0)).1

def back (z : D.J.E) : D.G.E × D.H.E := (D.torus.symm (z, 0)).1

/-- Matching the reference forms on one test set and the arithmetic
inputs of the prime-to-residue-characteristic isogeny calculation. -/
structure Calibration : Prop where
  test : ∃ S : Set D.J.E, MeasurableSet S ∧ D.J.form S ≠ 0 ∧ D.J.form S ≠ ∞ ∧
    (D.G.form.prod D.H.form) (D.project ⁻¹' S) = D.J.form S
  leading : D.J.leading = D.G.leading * D.H.leading
  localL : ∀ v, D.J.localL v = D.G.localL v * D.H.localL v
  reduction : ∀ v, ∃ (Ξ : Type) (_ : CommGroup Ξ) (_ : Finite Ξ) (f : Ξ →* Ξ) (n : ℕ),
    D.G.countPoints v * D.H.countPoints v = Nat.card f.ker * n ∧
    D.J.countPoints v = Nat.card (Ξ ⧸ f.range) * n
  lattice : ∀ v, D.J.lattice v = D.G.lattice v * D.H.lattice v

/-- Local inner transport for a tuple of representatives. -/
structure Inner where
  Z : Space
  identify : Z.E ≃ₜ+ D.G.E

variable {D} (I : D.Inner)

def Inner.μ : Measure I.Z.E := D.G.μ.map I.identify.symm

def Inner.project (z : I.Z.E × D.H.E) : D.J.E := D.project (I.identify z.1, z.2)

def Inner.back (z : D.J.E) : I.Z.E × D.H.E := (I.identify.symm (D.back z).1, (D.back z).2)

/-- The measured identification of the three centres with this inner form. -/
def Inner.Compatible : Prop :=
  Function.LeftInverse I.back I.project ∧ Function.RightInverse I.back I.project ∧
  I.μ.IsAddHaarMeasure ∧ (I.μ.prod D.H.μ).map I.project = D.J.μ ∧
  D.J.μ.map I.back = I.μ.prod D.H.μ

end Diagram
end CoveringCentres

open CoveringCentres

/-- Derive the centre isomorphism and the compatibility of the normalized
measures. Specialize it by inner transport even on a tuple without a global lift. -/
def CoveringCentresStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (D : Diagram V),
    (∃ e : (D.G.E × D.H.E) ≃ₜ+ D.J.E, (⇑e = D.project) ∧ ⇑e.symm = D.back) ∧
    (D.Calibration → (∀ v, D.J.countPoints v = D.G.countPoints v * D.H.countPoints v) ∧
      D.G.μ.IsAddHaarMeasure ∧ D.H.μ.IsAddHaarMeasure ∧ D.J.μ.IsAddHaarMeasure ∧
      D.J.scale = D.G.scale * D.H.scale ∧
      (D.G.μ.prod D.H.μ).map D.project = D.J.μ ∧
      ∀ I : D.Inner, I.Compatible)

end Langlands.Stabilization.Descent
