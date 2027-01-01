import Langlands.Stabilization.Local.Archimedean.RealWallInversion
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Central limits of transfer factors at a real wall -/

noncomputable section
set_option autoImplicit false
open scoped Topology
namespace Langlands.Stabilization.Local.Archimedean
open Filter Langlands.Endoscopy GeometricTransfer
open scoped RealStable

variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E}
  {X : Type} [TopologicalSpace X] (A : WallInversionChart Z R X)
  {G : MW.KSpace} {F : KOrbital.Data G} (P : KDiagram F)
  (U : ∀ e i, (F i).Rows (P.upper e).E)
  (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- `S j` indexes rank-one ambient data above the stable Levi row `j`.
`Y` includes inner forms and `T` indexes corresponding regular semisimple
directions in the derived centralizers. Only germs in the central
variable in general position are used. -/
structure WallFactorChart where
  S : A.J → Type
  Y : Type
  lift : A.I → Y
  T : ∀ j, S j → Y → Type
  pos : Filter V
  ne : pos.NeBot
  small : pos ≤ 𝓝 0
  row : ∀ j s y, T j s y → V → P.RegularRow U
  col : ∀ j s y, T j s y → V → KDiagram.Column G

namespace WallFactorChart
variable {A P U V} (D : WallFactorChart A P U V)

def factor (j : A.J) (s : D.S j) (y : D.Y) (t : D.T j s y) (z : V) : ℂ :=
  P.rowFactor U (D.row j s y t z) (D.col j s y t z)

/-- V.4.1 (1) for the maximal datum of the simply connected
centralizer, with the factor there normalized to one on matches. -/
def Descent (d : ∀ j, D.S j → D.Y → ℂˣ) : Prop :=
  ∀ j s, ∃ b : V →L[ℝ] ℂ, ∀ y t, ∀ᶠ z in D.pos,
    Complex.exp (b z) * D.factor j s y t z = d j s y

/-- On split directions one can use the ambient factors restricted to
the Levi for both representatives, as in the last paragraph of IX.4.4. -/
def Restriction : Prop :=
  ∀ j s i, ∃ (t : D.T j s (D.lift i)) (t₁ : D.T j s (D.lift A.one))
    (x : V → A.regular), ∀ᶠ z in D.pos,
    D.factor j s (D.lift i) t z = Z.rowFactor R (A.row (x z) j) (A.col (x z) i) ∧
    D.factor j s (D.lift A.one) t₁ z = Z.rowFactor R (A.row (x z) j) (A.col (x z) A.one)

end WallFactorChart

/-- IX.4.4 (4)–(5) and compatibility with the column ratios of (2).
The first limit includes the original component by taking `y = lift one`. -/
def RealWallFactorsStatement : Prop :=
  ∀ {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C}
    {R : ∀ e i, (C i).Rows (Z.upper e).E} {X : Type} [TopologicalSpace X]
    {A : WallInversionChart Z R X} {G : MW.KSpace} {F : KOrbital.Data G} {P : KDiagram F}
    {U : ∀ e i, (F i).Rows (P.upper e).E}
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : WallFactorChart A P U V)
    (d : ∀ j, D.S j → D.Y → ℂˣ), D.Descent d →
    (∀ j s y t, Tendsto (D.factor j s y t) D.pos (𝓝 (d j s y : ℂ))) ∧
    (D.Restriction → ∀ j s i,
      (d j s (D.lift i) : ℂ) * (d j s (D.lift A.one) : ℂ)⁻¹ = A.d j i)

end Langlands.Stabilization.Local.Archimedean
