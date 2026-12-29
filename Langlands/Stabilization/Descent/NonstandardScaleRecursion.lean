import Langlands.Stabilization.Descent.CoefficientEquations
import Langlands.Stabilization.Descent.NonstandardPlaces
import Langlands.Global.HeckeCharacter

/-! # Endoscopic recursion for dilation of pairs of tests in VI.5.7 -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global GeometricCoefficients StableCorrespondence Endoscopy.Weighted
open Endoscopy.Weighted.OrbitalGerm Endoscopy.SimultaneousTransfer

universe u

namespace Scale

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

/-- The product of the character components at all infinite places and
the finite places in `V`, on the principal idele of the rational scalar. -/
def factor (V : Finset (Place F)) (χ : HeckeCharacter F) (q : ℚ) (hq : q ≠ 0) : ℂ :=
  let a := diagonalUnits F (Units.mk0 (q : F) (by exact_mod_cast hq))
  ((∏ v : InfinitePlace F, χ.infiniteComponent v (infiniteIdeleProjection F v a)) *
    ∏ v ∈ V.toRight, χ.finiteComponent v (finiteIdeleProjection F v a) : ℂˣ)

def Unramified (V : Finset (Place F)) (χ : HeckeCharacter F) : Prop :=
  ∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → χ.IsUnramifiedAt v

/-- Test pairs to be compared, indexed by the actual class of each coefficient. -/
abbrev Pairs (S : GeometricCoefficients.System.{u} F V) :=
  ∀ i : S.Inner, (S.input i.val).Class →
    (S.input i.val).ordinary.Test → (S.input i.val).ordinary.Test → Prop

variable {S : GeometricCoefficients.System.{u} F V}

def EqualOn (R : Pairs S) (d : ∀ i : S.Inner, S.Values i.val) : Prop :=
  ∀ i O f g, R i O f g →
    d i O ((S.input i.val).ordinary.classOf f) = d i O ((S.input i.val).ordinary.classOf g)

/-- Match the first test and, for the dilated test, the transfer up to
the automorphic character of VI.5.7 (3). -/
def Transfers (R : Pairs S) (q : ℚ) (hq : q ≠ 0) : Prop :=
  ∀ (i : S.Inner) (j : (S.family i.val).J),
    let e := (S.family i.val).term j
    let B := S.input (S.child i.val j).val
    ∃ χ : HeckeCharacter F, Unramified V χ ∧
      ∀ O f g, R i O f g → ∀ T ∈ endoscopicClasses e.charts O,
        ∃ x y, R (S.child i.val j) T x y ∧
          ∀ r : e.rows.regular,
            e.rows.row r f = B.stable.orbital r.val (B.ordinary.classOf x) ∧
            e.rows.row r g =
              factor V χ q hq * B.stable.orbital r.val (B.ordinary.classOf y)

end Scale

/-- Given transfer of pairs and lower stability, equality on the invariant
coefficients is equivalent to equality on the stable coefficients. -/
def NonstandardScaleRecursionStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (q : ℚ) (hq : q ≠ 0),
    (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) →
    (∀ χ : HeckeCharacter F, Scale.Unramified V χ → Scale.factor V χ q hq = 1) ∧
    ∀ (S : GeometricCoefficients.System.{u} F V) (R : Scale.Pairs S),
      (∀ i : S.Inner, S.StableBelow i.val) → Scale.Transfers R q hq →
      (Scale.EqualOn R (fun i => (S.input i.val).invariant) ↔ Scale.EqualOn R S.SA)

end Langlands.Stabilization.Descent.Nonstandard
