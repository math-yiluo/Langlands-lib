import Langlands.AlgebraicGeometry.Picard.StalkTangent
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ResidueField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Topology.KrullDimension

/-! # Ordinary double points and semistable curves -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- The ring `k[[u, v]]/(uv)`: formal power series in two variables over `k` modulo the
product of the two variables. -/
abbrev NodeRing (k : Type u) [Field k] : Type u :=
  MvPowerSeries (Fin 2) k ⧸
    Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) k)}

/-- A point `x` of a scheme `X` over a field `k` is an ordinary double point if the completion
of the local ring `𝒪_{X,x}` at its maximal ideal is isomorphic, as a `k`-algebra, to
`k[[u, v]]/(uv)` (Bosch, Lütkebohmert and Raynaud, *Néron models*, §9.2, after
Definition 6, for curves over an algebraically closed field). The `k`-algebra structure of
`𝒪_{X,x}` comes from the structure morphism `p`. -/
def IsOrdinaryDoublePoint {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (x : X) : Prop :=
  letI := Langlands.AlgebraicGeometry.Picard.stalkAlgebraOver p x
  Nonempty (AdicCompletion (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x) ≃ₐ[k] NodeRing k)

/-- A scheme `X` over a field `k` is a semistable curve over `k` in the sense of the fibre
conditions of Bosch, Lütkebohmert and Raynaud, *Néron models*, §9.2, Definition 6: `X` is
reduced, connected and of dimension one, and every point of `X` is a smooth point (the stalk
map of `p` is formally smooth) or an ordinary double point. The definition is meant for an
algebraically closed field `k`, where it is applied to the geometric fibres of a family. -/
def IsSemistableCurveOverField {k : Type u} [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) : Prop :=
  IsReduced X ∧ ConnectedSpace X ∧ topologicalKrullDim X = 1 ∧
    ∀ x : X, (p.stalkMap x).hom.FormallySmooth ∨ IsOrdinaryDoublePoint p x

/-- The geometric point of `S` at `s` given by the algebraic closure of the residue field
of `s`. -/
abbrev geometricPointAt (S : Scheme.{u}) (s : S) :
    Spec (.of (AlgebraicClosure (S.residueField s))) ⟶ S :=
  Spec.algebraMap (S.residueField s) (AlgebraicClosure (S.residueField s)) ≫
    S.fromSpecResidueField s

/-- A semistable curve over a scheme `S` (Bosch, Lütkebohmert and Raynaud, *Néron models*,
§9.2, Definition 6, without the condition on the genus): a proper flat morphism
`f : X ⟶ S` whose fibre over the geometric point at each `s ∈ S`, given by an algebraic
closure of the residue field of `s`, is reduced, connected, one-dimensional and has only
ordinary double points as singularities. -/
def IsSemistableCurve {X S : Scheme.{u}} (f : X ⟶ S) : Prop :=
  IsProper f ∧ Flat f ∧ ∀ s : S, IsSemistableCurveOverField (pullback.snd f (geometricPointAt S s))

end Langlands.AbelianScheme
