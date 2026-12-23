import Langlands.Endoscopy.GenericIntertwining.PadicClassical
import Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

/-! # Products of normalized Weyl operators with the central character tested at the defect

AGIKMS v3 Proposition 1.7.2 on the operator models of
`Langlands.Endoscopy.GenericIntertwining`, for Tits lifts of classical Weyl
elements over a p-adic field, as in `ClassicalProductStatement`, with the central
character of `π` compared with the scalars of the parameter only at the defect
cocharacter `x` of the weight path, the one split central element whose value at
`-1` is the Tits correction of the lifts.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift Aubert.General
open scoped Classical

universe u v l g d

/-- `ClassicalProductStatement` with the central character hypothesis only at the
defect `x` of the weight path: if `π (x(-1))` is the scalar `J.torus x`, the
same-Levi family `R` for `π` is multiplicative on the pullbacks and `R'` for `r π`
is its conjugate, then with `B := J.factors …` the normalized operator of `t` with
scalar `B.direct` is the composite of the normalized operator of `r` with scalar
`B.first` and that of `s` on `r π` with scalar `B.second`, followed by the
identification `q.p.cast` of `s (r π)` with `t π`. -/
def ClassicalDefectProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (e : ReciprocityFamily F)
    (ε : Assignment.{u,v} F) (hε : IsSystem F e ε) (E : Extension F)
    (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
    (w : weilSubgroup F E), reciprocityUnits F e E w = -1 →
  ∀ (Φ : GeometricFrobenius F E) {k : Kind} {n : ℕ} (L M N : Levi k n), Form L →
  ∀ (a b : Signed n) (P : Path (Weight n)) (x : L.splitCenter) (c : Weight n → L.splitCenter)
    (A R : Path (Lattice n)),
    ClassicalWeight.Realizes L M N a b P x c → ClassicalFold.Realizes L M N a b A R →
  ∀ (J : PadicClassical.Parameter.{u,v} ψ w L P)
    {K : Type l} [Field K] [Algebra E.field K]
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
    {U : Frame k n K G} {D D' D'' : Parabolic G} (h : U.Realizes L D E.field)
    {r : Lift D D'} {s : Lift D' D''} {t : Lift D D''} (q : Correction h a b r s t)
    {V : Type d} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ D.M V)
    (Rπ : SameLeviFamily D.M π) (Rπ' : SameLeviFamily D'.M (r.act π)),
    (∀ v : V, π (Frame.eval h x (-1)) v = ((J.torus x.val).toMul : ℂ) • v) →
    (Rπ r.pullback t.pullback).comp (Rπ D.toLevi r.pullback) = Rπ D.toLevi t.pullback →
    (q.p.transports_pullback.left π 1).comp (Rπ r.pullback t.pullback) =
      (Rπ' D'.toLevi s.pullback).comp (r.transports_pullback.left π 1) →
    let B := J.factors R e ε hε μ Φ
    t.normalizedOperator π Rπ B.direct =
      (D''.map (q.p.cast π)).comp
        ((s.normalizedOperator (r.act π) Rπ' B.second).comp
          (r.normalizedOperator π Rπ B.first))

end Langlands.Endoscopy.GenericIntertwining
