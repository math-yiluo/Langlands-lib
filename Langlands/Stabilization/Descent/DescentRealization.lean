import Langlands.Stabilization.Descent.DescentChart
import Langlands.Stabilization.Descent.DescentSection
import Langlands.Stabilization.Descent.DescentInertia

/-! # Unramified realization of a descent cocycle in MW VII.6.4 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter Global GeometricCoefficients

namespace DescentChart

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  (R : DescentChart L)

/-- Lifting the degree-one class, allowing a coboundary in the quotient torus. -/
def HasLift (t : W → R.T) : Prop :=
  ∃ (u : W → R.T) (b : R.A), Continuous (R.j ∘ u) ∧
    (∀ w v, u (w * v) = u w * R.σ w (u v)) ∧
    ∀ w, R.q (u w) = R.q (t w) * (b⁻¹ * R.C.act₀ w b)

/-- The representative of the connecting map before dividing by locally trivial classes. -/
def obstruction (t : W → R.T) (s : R.T) (w : W) : ComplexGL L.n :=
  R.j (t w * (R.θ (t w))⁻¹ * s * (R.σ w s)⁻¹)

/-- Self-centralizing property of the connected fixed torus in the neutral centralizer. -/
def MaximalFixed (s : R.T) : Prop :=
  let H := connectedComponentIn {g | g ∈ L.dual ∧
    R.j s * L.twist * g = g * (R.j s * L.twist)} 1
  let U := connectedComponentIn {y | y ∈ R.j.range ∧ L.twist * y = y * L.twist} 1
  ∀ g ∈ H, (∀ y ∈ U, g * y = y * g) → g ∈ U

end DescentChart

/-- Realization and uniqueness up to torus equivalence for a projected cycle with
local central class and inertia comparisons. The lift is required only in cohomology. -/
def DescentRealizationStatement : Prop :=
  DescentSectionStatement.{0,0,0} → DescentInertiaStatement → DescentChartStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] (X : Triplet F) (V : Finset (Place F))
    (R : DescentChart X.L) (t : X.base.W → R.T) (s : R.T),
    R.C.IsCycle (R.q ∘ t, R.p s) → R.HasLift t →
    IsClosed (X.L.dual : Set (ComplexGL X.L.n)) →
    Module.End.IsSemisimple (Matrix.toLin' (R.j s * X.L.twist).val) → R.MaximalFixed s →
    (∀ v, Cohomologous (X.base.L.weilPullback (X.base.localization v).toMonoidHom)
      (X.a ∘ X.base.localization v) (R.obstruction t s ∘ X.base.localization v)) →
    ∀ {A C : Type} [CommGroup A] [Group C] [TopologicalSpace C] (P : InertiaCover X.L A C),
      (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → ∀ w ∈ X.base.weilInertia v,
        let u := X.base.localization (.inr v) w
        Nonempty (InertiaLift P R.j.range (R.j s) (R.j (t u)) (R.r u))) →
      IsCocycle X.base.L (R.obstruction t s) ∧
      ∃ (G : X.Datum) (d : R.Presentation G), d.t = t ∧ d.s = s ∧
        G.cocycle = R.obstruction t s ∧ X.UnramifiedOutside G V ∧
        ∀ (E : X.Datum) (e : R.Presentation E),
          (∃ x, G.IsEquivalence E (R.j x)) ↔
            ∃ b, e.pair = (R.q ∘ t, R.p s) * R.C.boundary b

end Langlands.Stabilization.Descent
