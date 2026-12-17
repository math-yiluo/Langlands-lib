import Langlands.Ngo.DeltaCodimension.StratumClosure

/-! # Codimension of a nonempty root valuation stratum -/

set_option autoImplicit false
noncomputable section

open Langlands.AlgebraicGeometry (schemeCodim)
open scoped ENat

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet

/-- At every level above twice the Jacobian order the stratum is represented
by a locally closed irreducible locus with the stated codimension. -/
def RootCodimensionStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P) (w : P.weylGroup) (ζ : k) (m : ι → ℕ),
    IsPrimitiveRoot ζ (orderOf w) → (rootStratum F w ζ m).Nonempty →
    let S := rootStratum F w ζ m
    let W := Local.lieAction k P w
    let e := stratumIndex k P w m
    (∀ a ∈ S, 2 * e = Local.discriminantOrder (invariantArc F a) + conductor W) ∧
    ∀ N : ℕ, 2 * e < N →
      let Z := jetStratum F w ζ m N
      Realizes S Z ∧ IsIrreducible Z ∧ arcCodim S = schemeCodim Z ∧
      schemeCodim Z = ↑(linearCost (rootForm k P) W ζ m (orderOf w * N) + e)

/-- Ngô's extra unit of codimension for positive local defect, with the
discriminant-conductor identity expressed in the ramified parameter. -/
def PositiveDefectStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P) (w : P.weylGroup) (ζ : k) (m : ι → ℕ),
    IsPrimitiveRoot ζ (orderOf w) → (rootStratum F w ζ m).Nonempty →
    ∀ δ : ℕ, 0 < δ →
      ∑ i, m i = orderOf w * (2 * δ + conductor (Local.lieAction k P w)) →
      ↑(δ + 1) ≤ arcCodim (rootStratum F w ζ m)

end Langlands.Ngo.DeltaCodimension
