import Langlands.Stabilization.Ordinary.Local.GermLiftWeights
import Langlands.Stabilization.Local.Weighted.GermConsequences

/-! # Centralizer rows in the elliptic comparison of weighted germs -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.GeometricTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Stabilization.Local.Weighted
open scoped Classical

set_option autoImplicit false

namespace Langlands.Stabilization.Ordinary.Local

section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    {J Y : Type} [Fintype Y]

/-- The centralizer terms for one input, when the split components agree.
`row` includes transfer to the ambient invariant quotient, before the
matrix weight `i`. The maps `push` include the passage from the simply
connected group and ordinary descent. -/
structure EllipticGermRows (i : J → ℂ) (row : J → Dist X.tests)
    (active : Set J) (levi : Set Y) (c : Y → ℂ) where
  B : Type
  [finite : Fintype B]
  w : B → ℂ
  W : GermLiftWeights (fun s : active => i s.val) w levi
  primed : active → Tests.{0,0}
  barred : B → Tests.{0,0}
  v : ∀ s, Dist (primed s)
  σ : ∀ b, Dist (barred b)
  pull : ∀ s, X.tests.Q →ₗ[ℂ] (primed s).Q
  change : ∀ s, Dist (primed s) →ₗ[ℂ] Dist (barred (W.p s))
  push : ∀ b, Y → X.tests.Q →ₗ[ℂ] (barred b).Q
  transfer : ∀ s, (pull s).dualMap (v s) =
    ∑ y, (c y * W.factor s y) • (push (W.p s) y).dualMap (change s (v s))

attribute [instance] EllipticGermRows.finite

namespace EllipticGermRows

variable {i : J → ℂ} {row : J → Dist X.tests} {active : Set J}
    {levi : Set Y} {c : Y → ℂ} (R : EllipticGermRows i row active levi c)

/-- Stable descent followed by the central translations and change of cover. -/
def Descent : Prop :=
  ∀ s : active, row s.val = ((R.W.D s).e * R.W.d s) • (R.pull s).dualMap (R.v s)

/-- Comparison of the unipotent germs on the two simply connected groups. -/
def Nonstandard : Prop :=
  ∀ s, R.change s (R.v s) = (R.W.D s).c⁻¹ • R.σ (R.W.p s)

/-- The barred endoscopic germ after transfer for the representative `y`. -/
def lower (y : Y) : Dist X.tests :=
  ∑ b, R.w b • (R.push b y).dualMap (R.σ b)

end EllipticGermRows
end

/-- Off the active parameters the upper terms vanish. The active sum
regroups into the barred endoscopic germs on Levi representatives only. -/
def EllipticGermRowsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X : SourceSpace F}
    {J Y : Type} [Fintype J] [Fintype Y] {i : J → ℂ} {row : J → Dist X.tests}
    {active : Set J} {levi : Set Y} {c : Y → ℂ},
    (∀ j ∉ active, row j = 0) →
    (active = ∅ → ∑ j, i j • row j = 0) ∧
    ∀ R : EllipticGermRows i row active levi c, R.Descent → R.Nonstandard →
      ∑ j, i j • row j = ∑ y with y ∈ levi, c y • R.lower y

end Langlands.Stabilization.Ordinary.Local
