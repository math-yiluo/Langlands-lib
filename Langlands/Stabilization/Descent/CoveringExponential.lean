import Langlands.Stabilization.Descent.CoveringChart
import Langlands.Stabilization.Descent.NonstandardModulus
import Langlands.Endoscopy.LieTrace.ChartDiscriminant
import Mathlib.MeasureTheory.Integral.Pi

/-! # Single products in exponential coordinates on the first cover in MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GroupScheme Nonstandard Nonstandard.Local Endoscopy.Weighted
open Endoscopy.SimultaneousTransfer MeasureTheory MulAction QuotientIntegration Filter CoveringChart
open scoped Classical _root_.Topology Nonstandard.Local GroupScheme.Lie.FieldLie
  Endoscopy.Weighted.RationalLie CategoryTheory.MonObj

universe u

namespace CoveringExponential

variable {F : Type} [Field F] [NumberField F] {v : Place F}

/-- An invariant piece of the exponential graph, with compact control of logarithms. -/
structure Window (A : LocalPin v) where
  exp : A.lie → rationalPoints A.group
  domain : Set A.lie
  graph : ∀ Y ∈ domain, IsLieExponential A.group Y (exp Y)
  invariant : ∀ Y ∈ domain, ∀ g : rationalPoints A.group, g • Y ∈ domain
  equivariant : ∀ Y ∈ domain, ∀ g : rationalPoints A.group, exp (g • Y) = g * exp Y * g⁻¹
  injective : Set.InjOn exp domain
  bounded : ∀ K, IsCompact K → ∃ L, IsCompact L ∧ ∀ Y ∈ domain, exp Y ∈ K → Y ∈ L

def groupRoot (A : LocalPin v) (y : rationalPoints A.group) : ℝ :=
  Real.sqrt (modulus v (Endoscopy.LieTrace.groupDiscriminant A.group y))

section LocalRow

variable {A B : LocalPin v} {t : Endoscopy.Nonstandard.Triple A B}
  {dg : Endoscopy.Nonstandard.AmbientHaar A} {dh : Endoscopy.Nonstandard.AmbientHaar B}

/-- Local geometric and measure hypotheses on a stable Lie class. -/
structure InRange (W : Window A) (i : Row t dg dh) : Prop where
  inside : ∀ Y ∈ stableToralClass A.pin i.X, Y ∈ W.domain
  regular : ∀ Y ∈ stableToralClass A.pin i.X,
    Nonempty (RegularModel (CategoryTheory.Iso.refl A.group) (W.exp Y))
  stable : ∀ Y ∈ stableToralClass A.pin i.X, ∀ y,
    geometricConjugate (CategoryTheory.Iso.refl A.group) (W.exp Y) y ↔
      y ∈ W.exp '' stableToralClass A.pin i.X
  positive : ∀ Y ∈ stableToralClass A.pin i.X,
    0 < orbitFactor A Y ∧ 0 < groupRoot A (W.exp Y)
  constant : ∀ Y ∈ stableToralClass A.pin i.X, ∀ Z ∈ stableToralClass A.pin i.X,
    orbitFactor A Y = orbitFactor A Z ∧ groupRoot A (W.exp Y) = groupRoot A (W.exp Z)
  finite : ∀ j, SigmaFinite (i.left.orbit j).dq

/-- Rational representatives of one regular stable group class, with the same
centralizers as the given Lie representatives. -/
structure Transversal (i : Row t dg dh) (y : Fin i.left.n → rationalPoints A.group) : Prop where
  regular : ∀ j, Nonempty (RegularModel (CategoryTheory.Iso.refl A.group) (y j))
  stable : ∀ j k, geometricConjugate (CategoryTheory.Iso.refl A.group) (y j) (y k)
  covers : ∀ j z, geometricConjugate (CategoryTheory.Iso.refl A.group) (y j) z →
    ∃ k, ∃ g : rationalPoints A.group, g * y k * g⁻¹ = z
  separates : ∀ j k, ∀ g : rationalPoints A.group, g * y j * g⁻¹ = y k → j = k
  centralizer : ∀ j, ∀ g : rationalPoints A.group,
    g • i.left.point j = i.left.point j ↔ g * y j * g⁻¹ = y j

end LocalRow

variable {V : Finset (Place F)} {A B : Pinned F}
  {T : Endoscopy.Nonstandard.Triple A B} (R : Presentation.{u} T V)

abbrev Representatives (i : Tuple R.D) := ∀ a, Fin (i a).left.n → rationalPoints (R.P a).group
abbrev Choices (i : Tuple R.D) := ∀ a, Fin (i a).left.n
abbrev Cosets (i : Tuple R.D) (j : Choices R i) (a : V) :=
  LeftQuotient (stabilizer (rationalPoints (R.P a).group) ((i a).left.point (j a)))

def weight (a : V) (y : rationalPoints (R.P a).group) : ℂ :=
  (groupRoot (R.P a) y : ℂ) / (((R.D.dg a).val (R.C.reference a)).toReal : ℂ)

def conjugates (i : Tuple R.D) (y : Representatives R i) (j : Choices R i)
    (q : ∀ a, Cosets R i j a) : GroupFamily R.P :=
  fun a => (q a).out⁻¹ * y a (j a) * (q a).out

/-- Enumeration of the stable sum and ordinary group orbital evaluation
in the reference Haar coordinates of the chart. -/
def Indexes (i : Tuple R.D) (y : Representatives R i) (s : R.U.input.stable.Index) : Prop :=
  ∃ k : Choices R i → R.U.input.ordinary.Index,
    R.U.input.stableRows s = ∑ j, Finsupp.single (k j) 1 ∧
    ∀ j φ, R.U.input.ordinary.orbital (k j) φ =
      (∏ a, weight R a (y a (j a))) *
      ∫ q, R.C.realize φ (conjugates R i y j q) ∂Measure.pi (fun a => ((i a).left.orbit (j a)).dq)

/-- Input on exponential domains and on the meaning of the ordinary indices. -/
structure Atlas (G : Germs R.D) where
  window : ∀ a, Window (R.P a)
  small : ∀ a, Small G a {i | InRange (window a) i}
  fallback : R.U.input.stable.Index
  rows : ∀ (i : Tuple R.D) (y : Representatives R i),
    (∀ a, Transversal (i a) (y a)) →
    (∀ a j, IsLieExponential (R.P a).group ((i a).left.point j) (y a j)) →
    ∃ s, Indexes R i y s

namespace Atlas

variable {R} {G : Germs R.D} (E : Atlas R G)

def points (i : Tuple R.D) : Representatives R i :=
  fun a j => (E.window a).exp ((i a).left.point j)

def index (i : Tuple R.D) : R.U.input.stable.Index :=
  if h : ∃ s, Indexes R i (E.points i) s then h.choose else E.fallback

def scale (i : Tuple R.D) (a : V) : ℂˣ :=
  let Y := (i a).source.choose
  let z := weight R a ((E.window a).exp Y) / (orbitFactor (R.P a) Y : ℂ)
  if h : z ≠ 0 then Units.mk0 z h else 1

def Matched (i : Tuple R.D) : Prop :=
  (∀ a, Transversal (i a) (E.points i a)) ∧
  (∀ a j, IsLieExponential (R.P a).group ((i a).left.point j) (E.points i a j)) ∧
  Indexes R i (E.points i) (E.index i) ∧
  ∀ a j, (E.scale i a : ℂ) = weight R a (E.points i a j) /
    (orbitFactor (R.P a) ((i a).left.point j) : ℂ)

def Products : Prop :=
  ∀ f φ, R.C.Extends f φ → ∀ᶠ i in boxes G,
    R.U.input.stable.eval (E.index i) (R.U.stableClass φ) =
      ∏ a, ((E.scale i a : ℂ) * (R.D.data a).left.orbital (i a) (f a))

end Atlas

variable {M : Presentations.{u}} {r : M.Row V}

structure Model (r : M.Row V) (G : Germs r.model.D) where
  atlas : Atlas r.model G

def Model.coordinates {G : Germs r.model.D} (m : Model r G) : Coordinates r :=
  ⟨G, m.atlas.index, m.atlas.scale⟩

end CoveringExponential

open CoveringExponential

/-- Exponentiate regular rows and compare single products, including the
specialization to the descended row on the first simply connected cover. -/
def CoveringExponentialStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A B : Pinned F} {T : Endoscopy.Nonstandard.Triple A B}
    {R : Presentation.{u} T V} {G : Germs R.D} (E : Atlas R G),
    (∀ᶠ i in boxes G, E.Matched i) ∧
    ((∀ φ, HasCompactSupport (R.C.realize φ)) → E.Products)) ∧
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {M : Presentations.{u}} {r : M.Row V} {G : Germs r.model.D} (m : Model r G),
    (∀ φ, HasCompactSupport (r.model.C.realize φ)) → m.coordinates.Products)

end Langlands.Stabilization.Descent
