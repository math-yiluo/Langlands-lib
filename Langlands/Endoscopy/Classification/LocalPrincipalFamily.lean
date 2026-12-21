import Langlands.Endoscopy.Classification.LocalPrincipalRows
import Langlands.Endoscopy.Classification.LocalPrincipalShifts

/-! # Central families of ambient rows -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open SimultaneousTransfer MeasureTheory
open scoped NNReal _root_.Topology
universe u g r b d

variable {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
  {θ : MulAut G.X} {τ : MulAut M.X}

/-- Compare ambient representatives over a central translate in the Levi.
One compact volume calibrates the two centralizer measures. The multiplier
left after removing the half modulus and the Jacobian stays fixed. -/
def Descent.Along (P : Descent G θ M τ) (z : Subgroup.center M.X) (x y : Orbit G θ) : Prop :=
  ∃ m : M.X, x.point = P.chart.j m ∧ y.point = P.chart.j (z.val * m) ∧
    (∃ K : Set G.X, IsCompact K ∧
      0 < x.measure.dh (Subtype.val ⁻¹' K) ∧
      x.measure.dh (Subtype.val ⁻¹' K) = y.measure.dh (Subtype.val ⁻¹' K)) ∧
    ∀ a b : ℝ≥0, P.chart.Jacobian m a → P.chart.Jacobian (z.val * m) b →
      x.discriminant * P.chart.root (z.val * m) * b =
        y.discriminant * P.chart.root m * a

/-- Compare the measured ambient lists along corresponding central elements. -/
def Row.Along (P : Descent G θ M τ) (Q : Descent H 1 N 1)
    (z : Subgroup.center M.X) (w : Subgroup.center N.X) (c : ℂˣ) (S T : Row G H θ) : Prop :=
  ∃ (e : S.source ≃ T.source) (f : S.target ≃ T.target),
    (∀ x, P.Along z x.val (e x).val ∧ T.factor (e x).val = c * S.factor x.val) ∧
    (∀ y, Q.Along w y.val (f y).val)

/-- Central translation of a Levi row with its factor character retained. -/
def Row.Translate (z : Subgroup.center M.X) (w : Subgroup.center N.X)
    (c : ℂˣ) (R U : Row M N τ) : Prop :=
  ∃ (e : R.source ≃ U.source) (f : R.target ≃ U.target),
    (∀ x, Orbit.Shift z x.val (e x).val ∧ U.factor (e x).val = c * R.factor x.val) ∧
    (∀ y, Orbit.Shift w y.val (f y).val)

/-- An adapted row at `t` and compatible adapted ambient rows near `1`,
away from the zeros of a nonzero polynomial. -/
def Row.CentralFamily {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (P : Descent G θ M τ) (Q : Descent H 1 N 1)
    (rows : Set (Row G H θ)) (z : Fˣ →ₜ* Subgroup.center M.X)
    (w : Fˣ →ₜ* Subgroup.center N.X) (χ : Fˣ →* ℂˣ) (t : Fˣ) (S : Row G H θ) : Prop :=
  S ∈ rows ∧ S.Adapted F P Q ∧ IsLocallyConstant χ ∧
    ∃ p : Polynomial F, p ≠ 0 ∧ ∀ᶠ a : Fˣ in 𝓝 1, p.eval (a : F) ≠ 0 →
      ∃ T ∈ rows, T.Adapted F P Q ∧ S.Along P Q (z (a / t)) (w (a / t)) (χ (a / t)) T

/-- Recover a Levi row at parameter `1`, even if ambient regularity fails
there. Its translate at `t` restricts from the specified ambient row. -/
def CentralFamilyStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : LocalGroup.{g}} {H : LocalGroup.{r}} {M : LocalGroup.{b}} {N : LocalGroup.{d}}
    {θ : MulAut G.X} {τ : MulAut M.X}
    [SecondCountableTopology M.X] [SecondCountableTopology N.X]
    [M.haar.IsMulRightInvariant] [N.haar.IsMulRightInvariant]
    (P : Descent G θ M τ) (Q : Descent H 1 N 1) (rows : Set (Row G H θ))
    (z : Fˣ →ₜ* Subgroup.center M.X) (w : Fˣ →ₜ* Subgroup.center N.X)
    (χ : Fˣ →* ℂˣ) (t : Fˣ) (S : Row G H θ),
    S.CentralFamily P Q rows z w χ t →
    ∃ R ∈ Row.enlarge {V | ∃ T ∈ rows, Row.Restricts F P Q V T},
      ∃ U : Row M N τ, U.Restricts F P Q S ∧ R.Translate (z t) (w t) (χ t) U

end Langlands.Endoscopy.Classification.PrincipalCuts
