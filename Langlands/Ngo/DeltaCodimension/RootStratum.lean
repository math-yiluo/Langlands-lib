import Langlands.Ngo.DeltaCodimension.Cartan
import Langlands.Ngo.DeltaCodimension.SplitDefect
import Langlands.Algebra.RootValuation.CartanJets

/-! # Root valuation strata in the split quotient -/

set_option autoImplicit false
noncomputable section

namespace Langlands.Ngo.DeltaCodimension

open Module RootValuation AffineJet
open scoped TensorProduct

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]

/-- Evaluate every toral function on the vector series with coefficients `y`. -/
def toralArc (y : ℕ → Local.toralLie k X) : toralAlgebra k X →ₐ[k] PowerSeries k :=
  SymmetricAlgebra.lift
    { toFun := fun z => PowerSeries.mk fun j => y j z
      map_add' := by
        intro a b
        apply PowerSeries.ext
        intro j
        simp
      map_smul' := by
        intro c a
        apply PowerSeries.ext
        intro j
        simp }

variable [Module.Free ℤ X] [Module.Finite ℤ X] {P : RootDatum ι X Y} [Finite P.weylGroup]

/-- The image of the twisted Cartan stratum of orders `m`, in quotient
coordinates `F`. Orders are measured in `u` with `t = u ^ orderOf w`. -/
def rootStratum (F : ToralGenerators k P) (w : P.weylGroup) (ζ : k) (m : ι → ℕ) :
    Set (Fin (finrank ℤ X) → PowerSeries k) :=
  {a | ∃ y ∈ cartanStratum (rootForm k P) (Local.lieAction k P w) ζ m,
    ∀ p : toralInvariants k P,
      PowerSeries.expand (orderOf w) (orderOf_pos w).ne' (invariantArc F a p) = toralArc y p.val}

/-- A choice of shifted coordinates realizes the intrinsic image by a polynomial
map, and for an algebraically closed coefficient field each exact fibre is finite. -/
def RootStratumImageStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [IsAlgClosed k] [Finite ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] [Finite P.weylGroup] (b : P.Base),
    GoodCharacteristic k b → ∀ (F : ToralGenerators k P) (w : P.weylGroup) (ζ : k) (m : ι → ℕ)
      (B : Basis (Fin (finrank ℤ X)) ℤ X)
      (E : TwistedBasis (Local.lieAction k P w) ζ (orderOf w) (finrank ℤ X))
      (g : Fin (finrank ℤ X) → MvPolynomial (Fin (finrank ℤ X)) (PowerSeries k)),
      E.IsTwist (cartanBasis k B) (F.polynomial B) g →
      let S := E.sourceArcs (rootForm k P) m
      rootStratum F w ζ m = evalArc g '' S ∧
      ∀ a, {x | x ∈ S ∧ evalArc g x = a}.Finite

/-- Evaluation of the full discriminant on the stratum, with orders compared
in the two parameters. -/
def StratumDiscriminantStatement : Prop :=
  ∀ (k ι X Y : Type*) [Field k] [Fintype ι] [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] (P : RootDatum ι X Y) [Finite P.weylGroup]
    (F : ToralGenerators k P) (w : P.weylGroup) (ζ : k) (m : ι → ℕ),
    ∀ a ∈ rootStratum F w ζ m,
      invariantArc F a (rootDiscriminant k P) ≠ 0 ∧
      orderOf w * Local.discriminantOrder (invariantArc F a) = ∑ i, m i

end Langlands.Ngo.DeltaCodimension
