import Langlands.Endoscopy.GeometricTransfer.KRegularRows

/-! # Inversion near a real wall on a K-space Levi -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.Archimedean
open Langlands.Endoscopy GeometricTransfer SimultaneousTransfer
open scoped RealStable

variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)
  (R : ∀ e i, (C i).Rows (Z.upper e).E)

/-- A neighbourhood in the torus chart, its strongly regular locus and
the rational and stable representatives used for inversion there. -/
structure WallInversionChart (X : Type) [TopologicalSpace X] where
  regular : Set X
  dense : Dense regular
  base : regular
  I : Type
  J : Type
  [fi : Fintype I]
  [fj : Fintype J]
  one : I
  col : regular → I → KDiagram.Column K
  row : regular → J → Z.RegularRow R
  root : ℂˣ
  idx : ℕ
  index_one : ∀ x, KDiagram.columnIndex C (col x one) = idx
  injective : ∀ x, Function.Injective (col x)
  transversal : ∀ x j a, Z.inRow R (row x j) a ↔ a ∈ Set.range (col x)
  determinant : ∀ x j i, (root : ℂ) = Z.rowRoot R (row x j) (col x i)
  size : Fintype.card I = Fintype.card J
  separate : ∀ x i k, i ≠ k → ∃ (σ : Equiv.Perm J) (a : ℂ), a ≠ 1 ∧
    ∀ j, (Z.rowFactor R (row x (σ j)) (col x i))⁻¹ * Z.rowFactor R (row x (σ j)) (col x k) =
      a * ((Z.rowFactor R (row x j) (col x i))⁻¹ * Z.rowFactor R (row x j) (col x k))
  variation : ∀ x j, ∃ c : ℂˣ, ∀ i,
    Z.rowFactor R (row x j) (col x i) = c * Z.rowFactor R (row base j) (col base i)

attribute [instance] WallInversionChart.fi WallInversionChart.fj

namespace WallInversionChart
variable {Z R} {X : Type} [TopologicalSpace X] (A : WallInversionChart Z R X)

def d (j : A.J) (i : A.I) : ℂ :=
  (Z.rowFactor R (A.row A.base j) (A.col A.base A.one))⁻¹ *
    Z.rowFactor R (A.row A.base j) (A.col A.base i)

def gamma (x : A.regular) (i : A.I) (f : KOrbital.I C) : ℂ :=
  (KOrbital.invariant C).tests.eval (A.col x i) f

/-- The transfer of the stable orbital evaluation after dividing
by the transfer factor at the distinguished representative. -/
def normalized (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI)
    (x : A.regular) (j : A.J) (f : KOrbital.I C) : ℂ :=
  (Z.rowFactor R (A.row x j) (A.col x A.one))⁻¹ *
    (Z.upper (A.row x j).1).orbital.tests.eval (A.row x j).2.val (L (A.row x j).1 f)

def scale : ℂ := (A.idx : ℂ) * (Fintype.card A.J : ℂ)⁻¹ * (A.root : ℂ)⁻¹

end WallInversionChart

/-- IX.4.4 (1)–(3), including (1) for the continuous extensions to
regular points that need not be strongly regular. -/
def RealWallInversionStatement : Prop :=
  ∀ {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)
    (R : ∀ e i, (C i).Rows (Z.upper e).E) {X : Type} [TopologicalSpace X]
    (A : WallInversionChart Z R X) [DecidableEq A.I]
    (L : ∀ e, KOrbital.I C →L[ℂ] (Z.upper e).SI),
    (∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) →
    (∀ x f, A.gamma x A.one f = A.scale * ∑ j, A.normalized L x j f) ∧
    (∀ f (g : X → ℂ) (h : A.J → X → ℂ), Continuous g → (∀ j, Continuous (h j)) →
      (∀ x : A.regular, g x = A.gamma x A.one f) →
      (∀ j (x : A.regular), h j x = A.normalized L x j f) →
      ∀ x, g x = A.scale * ∑ j, h j x) ∧
    (∀ x j f, A.normalized L x j f = (A.root : ℂ) *
      ∑ i, (KDiagram.columnIndex C (A.col x i) : ℂ)⁻¹ * A.d j i * A.gamma x i f) ∧
    ∀ i, (Fintype.card A.J : ℂ)⁻¹ * ∑ j, A.d j i = if i = A.one then 1 else 0

end Langlands.Stabilization.Local.Archimedean
