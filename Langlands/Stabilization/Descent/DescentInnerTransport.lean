import Langlands.Stabilization.Descent.DescentInnerCovers
import Langlands.Stabilization.Descent.DescentEndpointIdentity

/-! # The measured presentation before identifying the two covers -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Stabilization.Descent

open Global GroupScheme Endoscopy.Nonstandard Nonstandard

universe u

namespace DescentInner

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {G B : Pinned F}
  {T : Triple G B} {U : Triple G G}

abbrev Pairs (R : Presentation.{u} T V) := ↥(R.D.germPairs R.C R.E)

/-- Read a pair on a specified presentation as a row of a simultaneous selection. -/
def toRow (N : Presentations.{u}) (good : GoodPlaces T V) {R : Presentation.{u} T V}
    (e : N.atTriple F G B T V good = R) (x : Pairs R) : N.Row V where
  G := G
  H := B
  T := T
  good := good
  tests := e.symm ▸ x

namespace Identification

variable (a : Identification T) (R : SelfComparison.{u} U V)

/-- Use the same identity coefficient, with the second global group
identified through the inverse isomorphism. -/
def ordinary : Ordinary.{u} B V where
  system := R.U.system
  index := R.U.index
  identify := a.iso.groupIso.symm ≪≫ R.U.identify
  untwisted := R.U.untwisted
  dual := R.U.dual
  trivial := R.U.trivial
  levels := R.U.levels
  identity := R.U.identity
  one := R.U.one

/-- Use the original local coordinates and the forward isomorphism
on the second completed group. -/
def chart : Chart (a.ordinary R) R.P where
  identify v := R.C.identify v ≪≫
    (GroupScheme.baseChange (Spec.algebraMap F (Geometric.AtPlace F v.val))).mapIso a.iso.groupIso
  realize := R.C.realize
  faithful := R.C.faithful
  reference := R.C.reference
  compact := R.C.compact
  interior := R.C.interior
  graph := R.C.graph

/-- Compatibility with the global triple on the original groups. -/
def Specializes : Prop :=
  ∀ v, ∃ s : Specialization T (R.D.triple v),
    s.first.group = R.C.identify v ∧ s.second.group = (a.chart R).identify v

/-- A presentation on both original groups with the prescribed Haar coordinates. -/
def raw (s : a.Specializes R) : Presentation.{u} T V where
  U := R.U
  W := a.ordinary R
  P := R.P
  Q := R.P
  C := R.C
  E := a.chart R
  D := R.D
  specialize := s
  localData := R.localData
  source := R.germ
  target := ⟨R.germ.extend, R.germ.supported⟩

/-- The original pair, unchanged in the common local coordinates. -/
def transport (s : a.Specializes R) (x : Pairs (a.raw R s)) : Pairs R.presentation :=
  ⟨x.val, x.property⟩

/-- Both evaluations are retained separately, without using correspondence. -/
def Preserves (s : a.Specializes R) : Prop :=
  (∀ x, x ∈ (a.raw R s).D.germPairs (a.raw R s).C (a.raw R s).E ↔
    x ∈ R.D.germPairs R.C R.C) ∧
  ∀ (N : Presentations.{u}) (good : GoodPlaces U V)
    (e : N.atTriple F G G U V good = R.presentation) (x : Pairs (a.raw R s)),
    let r := toRow N good e (a.transport R s x)
    HEq r.tests.val x.val ∧
    r.first = (a.raw R s).C.value (a.raw R s).D.dg x.val.1 ∧
    r.second = (a.raw R s).E.value (a.raw R s).D.dh x.val.2

end Identification
end DescentInner

open DescentInner

/-- The common chart induces a measured presentation on the original
triple and transports its germ pairs to the chosen family. -/
def DescentInnerTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} {G B : Pinned F}
    {T : Triple G B} {U : Triple G G} (a : Identification T) (R : SelfComparison.{u} U V),
    (∀ y, U.j.push y = y) → ∃ s : a.Specializes R, a.Preserves R s

end Langlands.Stabilization.Descent
