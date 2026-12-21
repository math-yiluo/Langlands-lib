import Langlands.Endoscopy.Tempered.StandardRowStatement
import Langlands.Endoscopy.Tempered.SelectedTraceStatement
import Langlands.Endoscopy.Tempered.WeakGlobalization

/-! # Standard degrees in the restricted comparison -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open WeakGlobalization Real.RestrictedTrace Parameter.GlobalGL
open Langlands.Endoscopy.Classification

universe u v w i g r o a j k b t

namespace TablePlace

/-- Ranks for the chosen packet, Levi and generated family. The two ordered
factors refer to the actual twisted keys. The kernel test applies also to a
second lift of the very same standard parameter. -/
structure CriticalDegree (P : TablePlace.{u,v,w,i,g,r,o,a})
    {ι : Type j} [Fintype ι] {L : LocalData ι P.x.G.Weil}
    (U : Setting.{k,b}) (A : L.Simple U.C) : Prop where
  local_eq : L.N = P.x.G.degree
  global_eq : U.N = P.x.G.degree
  seed : degree U.seed = P.x.G.degree
  generators : ∀ s, Generated (C := U.C) U.seed s → ∀ e ∈ s, e.degree < P.x.G.degree
  inducing : degree A.glPart = (List.ofFn (fun l => P.B.C.dim (P.p.gl l))).sum
  residual : degree A.residual = P.p.residual.G.degree
  proper : 0 < P.p.t
  glBounds : 0 < degree A.glPart ∧ degree A.glPart < P.x.G.degree
  blocks : ∀ l, P.B.C.dim (P.p.gl l) < P.x.G.degree
  smaller : P.p.residual.G.Smaller P.x.G
  parts : Generated (C := U.C) U.seed A.glPart ∧ Generated (C := U.C) U.seed A.residual
  source : (P.B.group P.x).identity.toSubgroup.index = P.sourceIndex ∧
    P.sourceIndex = P.x.G.kind.index
  ordered : let d := P.D.choice P.x (P.p.component P.z)
    let y := d.pos.key
    let z := d.neg.key
    y.G.degree + z.G.degree = P.x.G.degree ∧
    (y.G.Smaller P.x.G ↔ 0 < z.G.degree) ∧ (z.G.Smaller P.x.G ↔ 0 < y.G.degree) ∧
    ((P.B.P P.x).family.centralRelations.mkQ (P.p.component P.z) ≠ 0 →
      y.G.Smaller P.x.G ∧ z.G.Smaller P.x.G) ∧
    P.targetIndex = y.G.kind.index * z.G.kind.index ∧
    (0 < y.G.degree → 0 < z.G.degree → P.targetIndex =
      (P.B.group y).identity.toSubgroup.index * (P.B.group z).identity.toSubgroup.index)
  repeated : ¬ Elliptic U.C U.seed
  lifts : ∀ p, U.standard p = U.seed → U.InFamily p ∧
    (Finite (Subgroup.center (U.centralizer p)) →
      (∃ v ∈ U.V, (U.diagram p).KernelTest v) ∧
      (L.series = .mok → ∀ v ∈ U.V, (U.diagram p).KernelTest v))

end TablePlace

/-- Specialize the archimedean tests and identify the ranks used in the
restricted global argument before the tempered conclusion. -/
def CriticalDegreeStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) {ι : Type j} [Fintype ι]
    (L : LocalData ι P.x.G.Weil), P.StandardRow L →
    ∀ (U : Setting.{k,b}) [CompactSpace (Global.AdeleQuotient U.E)]
      (A : L.Simple U.C), WeakGlobalization.Places.{j,k,b,u,t} U A → U.seed = A.param →
        A.Assembled → Spectrum.Tests (P := U) → P.CriticalDegree U A

end Langlands.Endoscopy.Tempered
