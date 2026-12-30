import Langlands.Stabilization.Descent.CoveringStable
import Langlands.Stabilization.Descent.DescentIndividual
import Langlands.Stabilization.Descent.ParameterLocalization

/-! # Application of the stable covering calculation in MW VII.5.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients DescentIdentity DescentIndividual
open scoped Classical

universe u v w

namespace CoveringSpecialization

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {S : System.{u} F V}

/-- Identity markings with the underlying parameter system and index fixed. -/
structure Marking (P : S.Parameters) (i : S.Inner) where
  source : Mark (P.data i.val)
  lower : ∀ j, Mark (P.data (S.child i.val j).val)
  preserves : ∀ j, (P.norm i.val j).torus (lower j).p.mu = source.p.mu

def Marking.node {P : S.Parameters} {i : S.Inner} (m : Marking P i) (t : ℝ) :
    CoveringStable.Node.{u} F V :=
  ⟨⟨S, P, i.val, m.source, m.lower, m.preserves⟩, i.property, t⟩

/-- The local class label is that of the marked global identity. It suffices
that restriction on torus parameters be injective at one place. -/
def AtIdentity {A : Input F V} (D : A.Parameters) (m : Mark D) (O : A.Class) : Prop :=
  D.loc m.p.classOf = D.chiV O ∧ ∃ v, Function.Injective (D.restriction v).torus

variable {P : DescentPlaces F} {R : Finset P.D.Y} {Y : DescentAssembly.Family.{w,u} P V R}
  {h : Y.H} {M : Nonstandard.Presentations.{u}} {r : M.Row V}

/-- The scalar in the first chart of the nonstandard comparison. -/
def volume (r : M.Row V) : ℂ :=
  ∏ a, (((r.model.D.dg a).val (r.model.C.reference a)).toReal : ℂ)

/-- For the elliptic group H̄ and its simply connected cover the two modified
numbers are τ(H̄) and one. The map on ordinary tests uses the reference
measure, while the stable map in the product uses the chart measures. -/
structure Model (B : Product Y h r) where
  down : Marking (Y.o h).params (Y.o h).index
  point : down.source.point = (Y.o h).identity
  params : r.model.U.system.Parameters
  up : Marking params r.model.U.index
  rational : ∀ i, (params.data i).RationalLocalization
  endoscopic : params.EndoscopicLocalization
  identity : AtIdentity (params.data r.model.U.index.val) up.source r.model.U.identityClass
  pull : (Y.o h).group.ordinary.Q →ₗ[ℂ] r.model.U.input.ordinary.Q
  projects : ∀ f, r.model.U.input.stable.classOf (pull f) =
    volume r • B.pull ((Y.o h).group.stable.classOf f)
  family : CoveringStable.Family.{u,v} F V
  index : family.I
  realizes : family.pair index = ⟨down.node (Y.o h).τ, up.node 1, pull⟩
  levels : ∀ i, (family.levels i).Realized

end CoveringSpecialization

open CoveringSpecialization

/-- MW VII.5.9, p. 832. Identify the class coefficient on the cover by
localization and deduce the stable pullback in `Product.Laws`. -/
def CoveringSpecializationStatement : Prop :=
  (∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {A : Input F V}
    (D : A.Parameters) (m : Mark D) (O : A.Class), AtIdentity D m O →
      D.fibre O = {m.p.classOf}) ∧
  (CoveringStableStatement.{u,v} → DescentIdentityStatement.{u} →
    CoveringEndoscopicStatement.{0} → Coefficient.ArthurKottwitzCoefficientStatement.{0} →
    CoveringLeviRatioStatement → CoveringUnipotentStatement.{0,0,0} →
    CoveringSplittingStatement → CoveringTraceStatement.{0,0,0} →
    ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
      {P : DescentPlaces F} {R : Finset P.D.Y} {Y : DescentAssembly.Family.{w,u} P V R}
      {h : Y.H} {M : Nonstandard.Presentations.{u}} {r : M.Row V}
      (B : Product Y h r) (C : Model.{u,v,w} B),
      (B.D.comp r.model.U.input.stable.classOf).comp r.model.U.input.ordinary.classOf =
        r.model.C.value r.model.D.dg →
      volume r ≠ 0 ∧ (C.up.node 1).stable = r.model.U.unipotent ∧
        B.D.comp B.pull = (↑(Y.o h).τ : ℂ)⁻¹ • (Y.o h).unipotent)

end Langlands.Stabilization.Descent
