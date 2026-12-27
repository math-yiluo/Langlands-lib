import Langlands.Stabilization.Descent.DescentBoundary
import Langlands.Stabilization.Descent.DescentProjection

/-! # Moving the obstruction into the first image in MW VII.6.9 (7) -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Filter DescentSquare DescentDiagram
open scoped RestrictedProduct

universe u v

namespace DescentAdjustment

/-- The local pair representing the sharp abelianization of the movers and
that representing the change in the global cocycle, in common coordinates. -/
structure LocalChange {L : DescentSquare.{u}} (P : L.Ambient) where
  g : P.S
  c : L.X.C
  sharp : L.Y.cycles
  change : L.target.cycles
  sharpB : ∀ σ : L.Γ, P.sc (sharp.val.2.1 σ) = g * (σ • g)⁻¹
  changeB : ∀ σ : L.Γ, P.sc (change.val.2.1 σ) = σ • g * g⁻¹
  sharpC : sharp.val.2.2 = L.sharp.c c
  changeC : L.ι change.val.2.2 = L.θ c / c

/-- A family of local parameters with prescribed conditions at the selected
places and unramified conditions outside. Integrality is required almost everywhere. -/
structure Places {ι : Type v} (M : ι → DescentSquare.{u}) where
  V : Finset ι
  G : ι → Type u
  C : ι → Type u
  [gGroup : ∀ i, Group (G i)]
  [cGroup : ∀ i, Group (C i)]
  K : ∀ i, Subgroup (G i)
  torus : ∀ i, Set (C i)
  f : ∀ i, G i →* (M i).target.H0
  b : ∀ i, C i →* (M i).target.H0
  D : ι → Type u
  allowed : ∀ i, Set (D i)
  integral : ∀ i, Set (D i)
  move : ∀ i, D i → G i → C i → D i

attribute [instance] Places.gGroup Places.cGroup

variable {ι : Type v} {M : ι → DescentSquare.{u}} (R : Places M)

/-- Local inputs from the level subgroups and the transported parameters. -/
def Places.Laws : Prop :=
  (∀ i ∈ R.V, ∀ k, R.b i k = 1) ∧
  (∀ᶠ i in cofinite, ∀ h ∈ R.K i, ∃ k, R.f i h = R.b i k) ∧
  (∀ᶠ i in cofinite, ∀ k, ∃ t ∈ R.torus i, R.b i k = R.b i t) ∧
  (∀ i, ∀ d ∈ R.allowed i, ∀ h k, (i ∈ R.V → k = 1) → R.move i d h k ∈ R.allowed i) ∧
  (∀ᶠ i in cofinite, ∀ d ∈ R.integral i, ∀ t ∈ R.torus i, R.move i d 1 t ∈ R.integral i)

def Places.Good (d : ∀ i, R.D i) : Prop :=
  (∀ i, d i ∈ R.allowed i) ∧ ∀ᶠ i in cofinite, d i ∈ R.integral i

/-- The first mover has finite support. The second is outside the selected
places and can be taken in the integral torus almost everywhere. -/
def Places.Prepared (h : ∀ i, R.G i) (k : ∀ i, R.C i) : Prop :=
  (∀ i ∈ R.V, k i = 1) ∧ ∀ᶠ i in cofinite, h i = 1 ∧ k i ∈ R.torus i

def Places.translate (d : ∀ i, R.D i) (h : ∀ i, R.G i) (k : ∀ i, R.C i) : ∀ i, R.D i :=
  fun i => R.move i (d i) (h i) (k i)

/-- The geometric transport calculation presented before evaluating the
change class. `rep` allows auxiliary choices in forming the obstruction. -/
def Places.Transport {Q : Type u} [CommGroup Q] {N : ∀ i, Subgroup (M i).target.H0}
    (P : ∀ i, (M i).Ambient) (reduce : Adeles M N →* Q)
    (rep : (∀ i, R.D i) → Q → Prop) : Prop :=
  ∀ d q, R.Good d → rep d q → ∀ h k, R.Prepared h k →
    ∃ a : Adeles M N, rep (R.translate d h k) (q * reduce a) ∧
      ∀ i, ∃ z : LocalChange (P i),
        R.f i (h i) * R.b i (k i) = (M i).q3.onH0 ((M i).Y.classOf z.sharp) ∧
        a i = (M i).target.classOf z.change

end DescentAdjustment

open DescentAdjustment

/-- The inverse identity for the local change, preparation of movers and
reduction of the relative class to the image of `q₁`. -/
def DescentAdjustmentStatement : Prop :=
  (∀ {L : DescentSquare.{u}} {P : L.Ambient} (z : LocalChange P),
    L.q3.cycles z.sharp * z.change = 1) ∧
  ∀ {ι : Type v} {M : ι → DescentSquare.{u}} (R : Places M), R.Laws →
    (∀ (x : Πʳ i, [R.G i, R.K i]) (y : ∀ i, R.C i),
      ∃ h k, R.Prepared h k ∧ ∀ i, R.f i (h i) * R.b i (k i) = R.f i (x i) * R.b i (y i)) ∧
    ∀ {Q₁ Q₂ Q₃ Q : Type u} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃] [CommGroup Q]
      [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃] [TopologicalSpace Q]
      (q₁ : Q₁ →ₜ* Q) (q₂ : Q₂ →ₜ* Q) (q₃ : Q₃ →ₜ* Q)
      {N : ∀ i, Subgroup (M i).target.H0} (reduce : Adeles M N →* Q)
      (P : ∀ i, (M i).Ambient) (rep : (∀ i, R.D i) → Q → Prop),
      (∀ s, ∃ (x : Πʳ i, [R.G i, R.K i]) (a : Adeles M N),
        q₂ s = reduce a ∧ ∀ i, a i = R.f i (x i)) →
      (∀ t, ∃ (y : ∀ i, R.C i) (b : Adeles M N), q₃ t = reduce b ∧ ∀ i, b i = R.b i (y i)) →
      R.Transport P reduce rep →
      ∀ d q, R.Good d → rep d q → q ∈ imageGroup q₁ q₂ q₃ →
        ∃ h k β, R.Prepared h k ∧ R.Good (R.translate d h k) ∧ rep (R.translate d h k) (q₁ β)

end Langlands.Stabilization.Descent
