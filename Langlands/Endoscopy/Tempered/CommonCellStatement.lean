import Langlands.Endoscopy.Tempered.OrdinaryLineStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker FiniteLocal
open scoped Classical

universe u v w i g r o a j t q f k

/-- Compare all inducing functionals using one Jacquet cell. The two
continuations and their compact subgroups may depend on the functional. -/
def CellEquations {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    (U : Subgroup G) (χ : U →* ℂˣ) (D : Parabolic G) (w : Lift D D)
    (τ : Representation ℂ D.M V) (T : (D.ind τ).IntertwiningMap (D.ind (w.act τ)))
    (L : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  IsSmooth (τ.comp D.split.projection) ∧ IsClosed (D.P : Set G) ∧
  ∃ C : JacquetCell U, IsClosed (C.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun b : D.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)) ∧
    IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) ∧
    ∀ ω : L, ω.val ≠ 0 → ∃ (Λ : functionals U χ (D.ind τ))
      (Λw : functionals U χ (D.ind (w.act τ))),
      JacquetValue C χ D τ ω.val Λ ∧ JacquetValue C χ D (w.act τ) ω.val Λw ∧
      w.WhittakerEquation τ T Λ Λw

namespace TablePlace.SignedSource
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} [NonarchimedeanGroup (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})

set_option maxHeartbeats 2000000 in
/-- The full group has a single open Bruhat cell. Allow all finite
residual Whittaker multiplicities, including two on a full orthogonal group. -/
def CommonCell (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) : Prop :=
  Cells P.parabolic (model P).project (model P).half U χ (S.A.prod S.N₀) (character S.α S.ξ) ∧
  (∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) ∧
  (∀ b, FiniteDimensional ℂ (functionals S.N₀ S.ξ (residualPart P b))) ∧
  ∀ c : P.p.Class, Nontrivial (functionals U χ (P.R.ind P.p c)) →
    ∃ (Z : P.R.GenericRealization P.p c) (u : Lift Z.model.D Z.model.D),
      u.rep = (Z.model.levi (1, S.ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ∧
      let π := P.R.linear.inducing P.p c
      let τ := Z.model.rep π
      CellEquations U χ Z.model.D u τ
        (u.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl))
        (functionals (S.A.prod S.N₀) (character S.α S.ξ) π)

end TablePlace.SignedSource

set_option maxHeartbeats 1000000 in
/-- Invariance under the actual self-intertwiner at a signed place
with arbitrary finite residual multiplicity on a common cell. -/
def CommonCellStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}) (U : Subgroup (P.B.group P.x).X)
    (χ : U →* ℂˣ), S.CommonCell U χ →
    ∀ (c : P.p.Class) (ℓ : functionals U χ (P.R.ind P.p c)) y,
      ℓ.val (P.R.selfMap P.p P.z c y) = ℓ.val y

end Langlands.Endoscopy.Tempered
