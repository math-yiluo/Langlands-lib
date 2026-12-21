import Langlands.Stabilization.Elliptic.SL2.TraceIndex
import Langlands.Stabilization.Coefficient.SL2Coefficient

/-! # The regular terms of Labesse–Langlands in determinant coordinates -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open Coefficient

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F]

/-- A weight on each adelic class in a geometric class. For orbital integrals
the weight includes the volume of the centralizer quotient. -/
abbrev Weights (F : Type) [Field F] [NumberField F] :=
  ∀ b : GeometricClass F (group F), AdelicClasses F (group F) b → ℂ

variable {p : ∀ E : Quadratics F, Presentation E} (I : TraceIndex p) (W : Weights F)

/-- Absolute summability over all nonsplit traces and adelic classes above them. -/
def SummableWeights : Prop :=
  Summable (fun v : Σ t : EllipticTrace F, AdelicClasses F (group F) (I.cl t) =>
    W (I.cl v.1) v.2)

/-- Sum over the rational classes in one geometric class, as in (5.7). -/
def rationalMass (b : GeometricClass F (group F)) : ℂ :=
  ∑' c : RationalClasses F (group F) b, W b (localize F (group F) b c)

/-- The trivial character term before division by two. -/
def stableMass (b : GeometricClass F (group F)) : ℂ := ∑' a, W b a

/-- The nontrivial character term for each regular rational torus point. -/
def HasTorusTerms (U : TorusPoints p → ℂ) : Prop :=
  ∀ (E : Quadratics F) (z : RegularPoints (p E).d),
    letI : Fact (¬ IsSquare (p E).d) := ⟨(p E).nonsquare⟩
    ∀ L : Labels z.val,
      U ⟨E, z⟩ = ∑' a, sign (p E).d (L.adelic a) * W (geometric z.val) a

/-- The coefficient dictionary in the quadratic coordinates of the given field. -/
structure TorusDatum (E : Quadratics F) where
  data : GlobalData F (slTwoDatum E.val E.property)
  coordinates : SL2Coordinates E.val E.property data

/-- The ordinary Kottwitz coefficient on this datum. -/
def TorusDatum.iota {E : Quadratics F} (D : TorusDatum E) : ℚ :=
  kottwitzCoefficient D.data

/-- The two divisors in the regular terms of (5.9), with one torus per
quadratic extension and the global endoscopic coefficient for that torus. -/
def LabesseLanglandsStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (p : ∀ E : Quadratics F, Presentation E)
    (I : TraceIndex p) (W : Weights F), SummableWeights I W →
    (∃! U : TorusPoints p → ℂ, HasTorusTerms W U) ∧
    Nonempty (∀ E : Quadratics F, TorusDatum E) ∧
    ∀ (U : TorusPoints p → ℂ), HasTorusTerms W U →
      Summable U ∧ Summable (fun t => rationalMass W (I.cl t)) ∧
      Summable (fun t => stableMass W (I.cl t)) ∧
      (∀ v, 2 * rationalMass W (I.cl (I.tr v)) = stableMass W (I.cl (I.tr v)) + U v) ∧
      ∀ (D : ∀ E : Quadratics F, TorusDatum E),
        (∀ E, (D E).iota = 1 / 4 ∧ (D E).iota = labesseLanglandsFactor) ∧
        Summable (fun E => ((D E).iota : ℂ) *
          ∑' z : RegularPoints (p E).d, U ⟨E, z⟩) ∧
        (∑' t, rationalMass W (I.cl t)) =
          (∑' t, stableMass W (I.cl t)) / 2 +
          ∑' E, ((D E).iota : ℂ) *
            ∑' z : RegularPoints (p E).d, U ⟨E, z⟩

end Langlands.Stabilization.Elliptic.SL2
