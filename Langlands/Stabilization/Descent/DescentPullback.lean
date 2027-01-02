import Langlands.Stabilization.Descent.CoveringSpecialization

/-! # The two forms of pullback at an identity parameter -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients Nonstandard CoveringSpecialization
open Endoscopy.Weighted.OrbitalGerm
open scoped Classical

universe u v

namespace DescentPullback

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} (P : S.Parameters) (i : S.Inner) (e : (S.input i.val).Point)
  {A : Pinned F} (U : Ordinary.{u} A V)

def lower : Dist (S.input i.val).stable :=
  (S.input i.val).lift.val.dualMap
    (P.SA i ((P.data i.val).chi ⟨_, Set.mem_range_self e⟩))

/-- A marked pair in a stable covering family with upper modified Tamagawa
number one and lower modified Tamagawa number `t`. -/
structure Model (t : ℝ) where
  down : Marking P i
  point : down.source.point = e
  params : U.system.Parameters
  up : Marking params U.index
  rational : ∀ j, (params.data j).RationalLocalization
  endoscopic : params.EndoscopicLocalization
  identity : AtIdentity (params.data U.index.val) up.source U.identityClass
  pull : (S.input i.val).ordinary.Q →ₗ[ℂ] U.input.ordinary.Q
  family : CoveringStable.Family.{u,v} F V
  index : family.I
  realizes : family.pair index = ⟨down.node t, up.node 1, pull⟩
  levels : ∀ j, (family.levels j).Realized

variable {P i e U} {t : ℝ} {Q : Pins V} (C : Chart U Q) (dg : Measures Q)

def mass : ℂ := ∏ a, (((dg a).val (C.reference a)).toReal : ℂ)

/-- A lift of one stable test agrees after pullback with the class of a
raw test having the prescribed exponential germ in the chart measures. -/
def Model.Matches (M : Model P i e U t) (y : (S.input i.val).stable.Q)
    (k : U.input.ordinary.Test) : Prop :=
  ∃ φ, U.input.stable.classOf (M.pull ((S.input i.val).lift.val y)) =
    U.input.stable.classOf (U.input.ordinary.classOf φ) ∧
    ExpGerm Q (C.realize (φ - mass C dg • k)) 0

end DescentPullback

open DescentPullback

/-- Specialize the stable covering comparison to a map on stable classes
or to the exponential germ of one test. -/
def DescentPullbackStatement : Prop :=
  CoveringStableStatement.{u,v} → DescentIdentityStatement.{u} →
  CoveringEndoscopicStatement.{0} → Coefficient.ArthurKottwitzCoefficientStatement.{0} →
  CoveringLeviRatioStatement → CoveringUnipotentStatement.{0,0,0} →
  CoveringSplittingStatement → CoveringTraceStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} {P : S.Parameters} {i : S.Inner} {e : (S.input i.val).Point}
    {A : Pinned F} {U : Ordinary.{u} A V} {t : ℝ} (M : DescentPullback.Model.{u,v} P i e U t)
    {Q : Pins V} (C : Chart U Q) (dg : Measures Q),
    (M.up.node 1).stable = U.unipotent ∧ mass C dg ≠ 0 ∧
    (∀ (D : Dist U.input.stable) (p : (S.input i.val).stable.Q →ₗ[ℂ] U.input.stable.Q),
      (D.comp U.input.stable.classOf).comp U.input.ordinary.classOf = C.value dg →
      (∀ f, U.input.stable.classOf (M.pull f) = mass C dg • p ((S.input i.val).stable.classOf f)) →
      D.comp p = (t : ℂ)⁻¹ • lower P i e) ∧
    (C.GermConditions → U.input.IsStable U.unipotent →
      ∀ y k, M.Matches C dg y k → (t : ℂ)⁻¹ * lower P i e y = C.value dg k)

end Langlands.Stabilization.Descent
