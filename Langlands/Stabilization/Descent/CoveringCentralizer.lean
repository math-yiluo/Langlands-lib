import Langlands.Stabilization.Descent.CoveringSpecialization

/-! # The centralizer covering calculation of MW VII.5.8 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients Nonstandard CoveringSpecialization
open Endoscopy.Weighted.OrbitalGerm Filter
open scoped Classical

universe u v

namespace CoveringCentralizer

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V} {P : S.Parameters} {i : S.Inner} {x : (P.data i.val).Param}
  {M : Presentations.{u}}

/-- Reference compact factors in the second chart of VI.5.6. -/
def mass (r : M.Row V) : ℂ :=
  ∏ a, (((r.model.D.dh a).val (r.model.E.reference a)).toReal : ℂ)

/-- The connected centralizer and its simply connected cover as an
occurrence of the comparison in VII.4.6. The shared covolume is used
in the modified Tamagawa number downstairs. -/
structure Model (D : P.CentralizerData i x) (r : M.Row V) (vol : ℝ) where
  down : Marking D.params D.index
  point : down.source.point = D.identity
  params : r.model.W.system.Parameters
  up : Marking params r.model.W.index
  rational : ∀ j, (params.data j).RationalLocalization
  endoscopic : params.EndoscopicLocalization
  identity : AtIdentity (params.data r.model.W.index.val) up.source r.model.W.identityClass
  pull : D.group.ordinary.Q →ₗ[ℂ] r.model.W.input.ordinary.Q
  family : CoveringStable.Family.{u,v} F V
  index : family.I
  realizes : family.pair index = ⟨down.node ((D.model.central.tau : ℝ) / vol), up.node 1, pull⟩
  levels : ∀ j, (family.levels j).Realized

variable {D : P.CentralizerData i x} {r : M.Row V} {vol : ℝ}

/-- The chosen stable test has the prescribed descent rows. The pullback
of its lift is represented in the stable quotient by a test agreeing
with the chart test in Haar coordinates up to zero exponential germ. -/
def Model.Matches (C : Model D r vol) (f : (S.input i.val).stable.Q) : Prop :=
  ∃ (y : D.group.stable.Q) (φ : r.model.W.input.ordinary.Test),
    (∀ᶠ a in D.rows.near, D.group.stable.eval a y = (S.input i.val).stable.eval (D.rows.insert a) f) ∧
    r.model.W.input.stable.classOf (C.pull (D.group.lift.val y)) =
      r.model.W.input.stable.classOf (r.model.W.input.ordinary.classOf φ) ∧
    ExpGerm r.model.Q (r.model.E.realize (φ - mass r • r.tests.val.2)) 0

end CoveringCentralizer

/-- The scalar covering identity used before the cancellation of the
component order in VII.5.8. -/
def CoveringCentralizerStatement : Prop :=
  CoveringSpecializationStatement.{u,v,0} → CoveringStableStatement.{u,v} →
  DescentIdentityStatement.{u} → CoveringEndoscopicStatement.{0} →
  Coefficient.ArthurKottwitzCoefficientStatement.{0} →
  CoveringLeviRatioStatement → CoveringUnipotentStatement.{0,0,0} →
  CoveringSplittingStatement → CoveringTraceStatement.{0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} {P : S.Parameters} {i : S.Inner} {x : (P.data i.val).Param}
    (D : P.CentralizerData i x) {M : Presentations.{u}} (r : M.Row V) (vol : ℝ)
    (C : CoveringCentralizer.Model.{u,v} D r vol),
    vol ≠ 0 → D.stableUnipotent ∈ geometricAt D.group.stable D.rows.near →
    r.model.W.input.IsStable r.model.W.unipotent →
    ∀ f, C.Matches f →
      (C.up.node 1).stable = r.model.W.unipotent ∧
      (D.model.central.tau : ℂ)⁻¹ * D.stableUnipotent (D.descent f) =
        (vol : ℂ)⁻¹ * r.second

end Langlands.Stabilization.Descent
