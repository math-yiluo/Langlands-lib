import Langlands.Stabilization.Descent.UnitaryCoefficient
import Langlands.Stabilization.Descent.ParameterChambers
import Langlands.Stabilization.Descent.DescentFinal

/-! # The full unipotent evaluation at the unitary identity -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical
namespace Langlands.Stabilization.Descent

open Global GroupScheme TwistedElliptic TwistedElliptic.Centralizer PrenormParameters
open GeometricCoefficients (Input)
open DescentAssembly Endoscopy.SimultaneousTransfer Endoscopy.TwistedConjugacy

universe u v w

open UnitaryOrbit

local instance (C : Chart) (U : C.Levels) :
    MulDistribMulAction (Field.absoluteGaloisGroup ℚ) (C.places U).G :=
  (C.places U).actG

namespace UnitaryOrbit

/-- The rational volume data use the stable subgroup and the rational image
of the identity component in the given unitary chart. -/
def Chart.atIdentity (C : Chart) (m : DescentUniform.Volume.{u}) : Prop :=
  ∃ e : m.I ≃* stablePoints C.hG C.θ 1,
    ∀ a, a ∈ m.G ↔ (e a).val ∈ neutralPoints C.Z.hom

/-- Compatibility at the base member of a representative family. The
coefficient formula and the comparison of measures are separate inputs. -/
structure AtBase {C : Chart} {F : Diagonal C} {M : Model F.A C.D}
    {B : PrenormParameters.Comparison M} {J : ClassComparison C.hG B}
    {V : Finset (Place ℚ)} {A : Input ℚ V} {D : A.Parameters}
    (T : Alignment J D) (p : MW.Parameter F.A C.D) (H : ChamberComparison B)
    (U : C.Levels) {R : Finset (C.places U).D.Y} (d : R)
    {Y : Family.{u,v} (C.places U) V R} (Z : Family.Cover.{w,u,v} Y)
    (L : DescentFinal.Rational Z (A := A)) : Prop where
  representatives : (C.places U).Represents V R
  base : d.val = (C.places U).D.base
  coords : Z.C = M.coords
  pair : HEq Z.p (B.pair p.val)
  chambers : HEq Z.chambers H.H
  fibre : L.fibre = T.fibre
  label : ∀ z : R, z.val ∈ L.fibre (L.label z)
  full : (L.chart d).C.i.range = geomFull C.hG C.θ 1
  stable : (L.i d).range = (L.chart d).E.j.range.comap ((L.chart d).C.i.comp
    (fixedGroup (Field.absoluteGaloisGroup ℚ) (L.chart d).C.Z).subtype)
  injective : Function.Injective (L.i d)
  volume : C.atIdentity (Y.m d)
  group : (Z.base d).G = identityComponent C.Z.group
  untwisted : (Z.base d).X.twist = Iso.refl _
  trivial : Y.ω = 1

end UnitaryOrbit

/-- The normalized subsum of VII.8.4 for the rational identity is the
unipotent distribution evaluated on the descended test. The formula of
VI.2.3(7) identifies this value in the global invariant distribution. -/
def UnitaryEvaluationStatement : Prop :=
  ∀ (C : Chart) (F : Diagonal C) (x : Geom C.L.group) (p : MW.Parameter F.A C.D),
    C.m x = g C.a → F.realizes x p →
    ∀ (M : Model F.A C.D) (B : PrenormParameters.Comparison M) (J : ClassComparison C.hG B)
      (H : ChamberComparison B) (V : Finset (Place ℚ)) (A : Input ℚ V) (D : A.Parameters)
      (T : Alignment J D) (U : C.Levels) (R : Finset (C.places U).D.Y) (d : R)
      (Y : Family.{u,v} (C.places U) V R) (Z : Family.Cover.{w,u,v} Y)
      (L : DescentFinal.Rational Z (A := A)), AtBase T p H U d Z L →
      let O₁ := T.ordinary (unitaryPoint C)
      let E := {z : R // L.label z = O₁}
      let n := Nat.card (Z.chambers.fix Z.p)
      let a := Z.unipotent d (Z.f d)
      L.label d = O₁ ∧ Nat.card E = 1 ∧ Nat.card Z.Weyl = 4 ∧ n = 1 ∧
      (L.chart d).C.rationalIndex = 1 ∧ (Y.m d).G.index = 1 ∧
      ((Y.m d).G.map (L.i d)).index = 1 ∧
      (∀ W, (((Y.m d).G.map (L.i d)).index : ℂ)⁻¹ *
        (Y.ω (Y.b W d) : ℂ) * Z.unipotent d (Z.f d) = a) ∧
      (∀ W, (n : ℂ)⁻¹ * (∑ z : E, Z.contribution W z.val) = a) ∧
      (∀ W, (Y.m d).τ ≠ 0 → Z.Comparison W d →
        ((Y.m d).mass : ℂ) * Z.average W d (Z.f d) = a) ∧
      ∀ f : A.ordinary.Q, (∀ᶠ W in atTop, L.Formula D f W d) →
        D.coeff O₁ f = a ∧
        (D.RationalLocalization → D.invariant (T.parameter p) f =
          a + (∑ᶠ O ∈ T.others p, D.coeff O) f)

end Langlands.Stabilization.Descent
