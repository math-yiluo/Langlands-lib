import Langlands.Endoscopy.GenericIntertwining.PadicClassical

/-! # Arithmetic data for the p-adic classical lift multipliers -/

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem

universe u v

namespace PadicClassical

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
  (ψ : AdditiveCharacter F E)

/-- Local constants, Haar measure and Weil lifts used by the three factors
of the normalized product over the same p-adic field. -/
structure Constants where
  e : ReciprocityFamily F
  ε : Assignment.{u,v} F
  system : IsSystem F e ε
  μ : SelfDualMeasure F E ψ
  Φ : GeometricFrobenius F E
  w : weilSubgroup F E
  neg : reciprocityUnits F e E w = -1

variable {F E ψ}

/-- Record the actual quadratic field in a nonsplit rank-one normalization. -/
def Splitting.IsQuadraticOver (L : Extension F) : Splitting F E ψ → Prop
  | .split => False
  | .quadratic B _ _ _ _ _ => B.L = L

end PadicClassical

open PadicClassical

/-- For any p-adic base in the common closure one can choose the arithmetic
inputs. The reciprocity and epsilon systems are unique. For every quadratic
extension one can also construct the rank-one splitting data. -/
def PadicScalarDataStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)
    (ψ : AdditiveCharacter F E),
    (∃ C : Constants.{u,v} F E ψ,
      ∀ (e : ReciprocityFamily F) (ε : Assignment.{u,v} F), IsSystem F e ε →
        C.e = e ∧ C.ε = ε) ∧
    ∀ (L : Extension F), E.field ≤ L.field →
      Module.finrank F.Carrier L.field = 2 * Module.finrank F.Carrier E.field →
      ∃ S : Splitting F E ψ, S.IsQuadraticOver L

end Langlands.Endoscopy.GenericIntertwining
