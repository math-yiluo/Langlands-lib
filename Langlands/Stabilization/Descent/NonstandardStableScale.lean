import Langlands.Stabilization.Descent.NonstandardLeviScale
import Langlands.Stabilization.Descent.NonstandardScaleRecursion
import Langlands.Stabilization.Descent.NonstandardScaledComparison

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Descent.Nonstandard

open Global GroupScheme Langlands.Stabilization.Geometric GeometricCoefficients
open Local Endoscopy.Nonstandard Endoscopy.Weighted
open scoped Local

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {B : Pinned F} {Q : Pins V} {W : Ordinary.{u} B V}

/-- A single system of Levi expansions for all the pairs at each active
class. Both invariant evaluations occur as the respective ambient blocks. -/
def Scale.Expanded {S : GeometricCoefficients.System.{u} F V} (R : Scale.Pairs S)
    (q : ℚ) : Prop :=
  ∀ i O, (∃ f g, R i O f g) →
    let A := S.input i.val
    ∃ (E : Scale.Expansion V) (G : E.Λ), E.Compatible q ∧
      Nonempty ((E.group G).group ≅ A.X.group.G) ∧
      (∀ v, Nonempty ((E.pins G v).group ≅
        (GroupScheme.baseChange (Spec.algebraMap F (AtPlace F v.val))).obj (E.group G).group)) ∧
      ∃ realize : A.ordinary.Test →ₗ[ℂ] (GroupFamily (E.pins G) → ℂ),
        Function.Injective realize ∧ ∀ f g, R i O f g → ∃ t,
          ExpGerm (E.pins G) (realize f) (E.lie G t) ∧
          ExpGerm (E.pins G) (realize g) (Parabolic.pull q (E.lie G t)) ∧
          A.invariant O (A.ordinary.classOf f) = E.block E.J G G t ∧
          A.invariant O (A.ordinary.classOf g) = E.block E.K G G t

/-- One pair of exponential extensions for each product test suffices. -/
def Chart.Paired (E : Chart W Q) (R : Scale.Pairs W.system) (q : ℚ) : Prop :=
  ∀ g : TestFamily Q, ∃ φ ψ, R W.index W.identityClass φ ψ ∧ E.Extends g φ ∧
    ExpGerm Q (E.realize ψ) (Parabolic.pull q (productTest Q g))

/-- Rational rescaling in VI.5.7 under geometric expansion and transfer
hypotheses. The conclusion includes both directions on matching tests. -/
def NonstandardStableScaleStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (V : Finset (Place F)) (q : ℚ) (hq : q ≠ 0),
    (∀ v : FinitePlace F, (Sum.inr v : Place F) ∉ V → IsScaleUnit v q) →
    ∀ (B : Pinned F) (Q : Pins V) (W : Ordinary.{u} B V) (E : Chart W Q)
      (R : Scale.Pairs W.system),
    (∀ i : W.system.Inner, W.system.StableBelow i.val) → Scale.Transfers R q⁻¹ (inv_ne_zero hq) →
    Scale.Expanded R q → E.Paired R q → E.GermConditions →
    Scale.EqualOn R (fun i => (W.system.input i.val).invariant) ∧
    Scale.EqualOn R W.system.SA ∧ (∀ dh, E.ScaleInvariant dh q) ∧
    ∀ (A : Pinned F) (P : Pins V) (U : Ordinary.{u} A V) (C : Chart U P)
      (D D' : Comparison P Q), D'.dg = D.dg → D'.dh = D.dh →
      (∀ v, Scaled (D.triple v) (D'.triple v) q) →
      ∀ k d : ℕ, (∀ v, RegularDimensions (Q v) k d) →
      (D.EqualOnMatches C E ↔ D'.EqualOnMatches C E)

end Langlands.Stabilization.Descent.Nonstandard
