import Langlands.Stabilization.Local.TwistedGeometric

/-! # Transport of neutral Haar measures in the source chart -/

noncomputable section
namespace Langlands.Stabilization.Local.Weighted.OrbitTransport
open GroupScheme Endoscopy.SimultaneousTransfer Endoscopy.GeometricTransfer MeasureTheory Twisted
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj NNReal
attribute [local instance] twistedPointTotallyDisconnected

universe w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}
  {N : Type} [PartialOrder N] [Fintype N] {G : N → SourceSpace F}
  {L : ∀ g, SourceLevi (G g) M} {D : PointFamily.{w} L} (P : PointMeasures D)

/-- The transported centralizer measure is `c` times the chosen target measure. -/
def Ratio (p x : rationalPoints M.G) (c : ℝ≥0) : Prop :=
  let q := (rationalTwist M.α).conj x p
  let i := P.reference
  c ≠ 0 ∧ ∃ e : neutralPoints (D.A p i).C.i ≃ₜ* neutralPoints (D.A q i).C.i,
    (∀ a, (e a).val = x⁻¹ * a.val * x) ∧ Measure.map e (P.m p i).dh = c • (P.m q i).dh

/-- Explicit scalar on orbital distributions for independently normalized measures. -/
def factor (p x : rationalPoints M.G) (c : ℝ≥0) : ℂ :=
  let q := (rationalTwist M.α).conj x p
  let i := P.reference
  (c : ℂ) * ((M.D.ω x)⁻¹ : ℂˣ).val * sqrtDiscriminant M.α (D.A q i).jordan.s /
    sqrtDiscriminant M.α (D.A p i).jordan.s

end Langlands.Stabilization.Local.Weighted.OrbitTransport
