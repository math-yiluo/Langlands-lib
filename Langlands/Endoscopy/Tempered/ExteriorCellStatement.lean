import Langlands.Endoscopy.Tempered.CommonCellStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker FiniteLocal MeasureTheory
open scoped Classical

universe u v w i g r o a j t q f k

/-- The exceptional comparison for all inducing functionals on a
common cell. The conjugate cell uses the transported Haar measure. -/
def ExteriorEquations {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    (H U : Subgroup G) (χ : U →* ℂˣ) (δ : G) (P : Parabolic G) (u : Lift P P)
    (τ : Representation ℂ P.M V) (T : (P.ind τ).IntertwiningMap (P.ind (u.act τ)))
    (L : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  u.rep ∉ H ∧ IsSmooth (τ.comp P.split.projection) ∧ IsClosed (P.P : Set G) ∧
  ∃ (Q : Parabolic G) (ε : Conjugator P Q) (C C' : JacquetCell U)
    (q : C.domain ≃ₜ* C'.domain),
    ε.rep = δ ∧ C.long ∈ H ∧ C'.long = δ * C.long * δ⁻¹ ∧
    (∀ n, (q n : G) = δ * (n : G) * δ⁻¹) ∧ MeasurePreserving q C.μ C'.μ ∧
    IsClosed (C.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun b : P.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)) ∧
    IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) ∧
    ∀ ω : L, ω.val ≠ 0 → ∃ (Λ : functionals U χ (P.ind (u.act τ)))
      (Λ' : functionals U χ (Q.ind (ε.toLift.act τ))),
      JacquetValue C χ P (u.act τ) ω.val Λ ∧ JacquetValue C' χ Q (ε.toLift.act τ) ω.val Λ' ∧
      u.ExceptionalEquation ε τ T Λ' Λ

namespace TablePlace.SignedSource
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} [NonarchimedeanGroup (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})

set_option maxHeartbeats 2400000 in
/-- Full heredity with two residual functionals in total. They may both
belong to the same residual occurrence. -/
def ExteriorCell : Prop :=
  let s := P.p.component P.z + (P.B.P P.x).sArthur
  P.B.C.kind (P.B.P P.x).group = .evenO ∧ s ∉ (P.B.P P.x).family.plus ∧
  (∃ n, Nonempty (P.R.Splitting P.p n)) ∧
  ∃ (δ : (P.B.group P.x).X) (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ),
    δ ∉ P.H ∧ δ ^ 2 = 1 ∧ U ≤ P.H ∧ Outer.Preserves δ U χ ∧
    DetectsOuterGeneric P.B P.x P.D s δ U χ ∧
    (∀ h, Outer.AtMostOne U χ (packetRep P.B P.x h)) ∧
    Cells P.parabolic (model P).project (model P).half U χ (S.A.prod S.N₀) (character S.α S.ξ) ∧
    (∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) ∧
    (∀ b, FiniteDimensional ℂ (functionals S.N₀ S.ξ (residualPart P b))) ∧
    (∑ b : P.residualOcc, Module.finrank ℂ (functionals S.N₀ S.ξ (residualPart P b))) = 2 ∧
    ∀ c : P.p.Class,
      let π := P.R.linear.inducing P.p c
      let L := functionals (S.A.prod S.N₀) (character S.α S.ξ) π
      Nontrivial L → ∃ (Z : P.R.GenericRealization P.p c) (u : Lift Z.model.D Z.model.D),
        u.rep = (Z.model.levi (1, S.ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ∧
        let τ := Z.model.rep π
        ExteriorEquations P.H U χ δ Z.model.D u τ
          (u.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)) L

end TablePlace.SignedSource

set_option maxHeartbeats 1200000 in
/-- The exterior action on the full induction for one Bruhat cell,
without any residual multiplicity-one assumption on the full group. -/
def ExteriorCellStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}), S.ExteriorCell → P.OuterData

end Langlands.Endoscopy.Tempered
