import Langlands.Stabilization.Descent.DescentFactors
import Langlands.Stabilization.Descent.DescentRows
import Langlands.Stabilization.Descent.DescentProjection
import Langlands.Topology.ComplexCharacterExtension

/-! # Weighted transferred classes and the descent character -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Endoscopy.SimultaneousTransfer

universe u v w

/-- One weighted transfer to a common stable orbital quotient. -/
structure DescentTerm (B : Tests.{v,w}) where
  A : Tests.{v,w}
  M : Matching A B
  T : A.Q →ₗ[ℂ] B.Q
  matching : M.IsTransfer T
  f : A.Test
  weight : ℂˣ

namespace DescentTerm

variable {B : Tests.{v,w}}

/-- The summand of VII.7.8(4). -/
def value (Y : DescentTerm B) : B.Q :=
  (Y.weight : ℂ) • Y.T (Y.A.classOf Y.f)

/-- Compare the term at y with that at 1. `W` indexes the places outside V. -/
structure Comparison (W : Type u) (Y base : DescentTerm B) where
  outside : DescentOutside.{u,u} W
  rows : DescentRows Y.M base.M
  i : ℂˣ
  g : ℂˣ
  weight : Y.weight = outside.h
  baseWeight : base.weight = outside.star
  laws : rows.Laws Y.f base.f outside.change i g

end DescentTerm

/-- Equation (5) and the vanishing lemma of VII.7.8 under the local transfer,
representative and character comparison hypotheses. -/
def DescentTransferStatement : Prop :=
  ∀ (D U : Type u) [Fintype D] [CommGroup U] [Fintype U] (e : D ≃ U)
    (Q₁ Q₂ Q₃ : Type u) [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃]
    [IsTopologicalGroup Q₁] [IsTopologicalGroup Q₂] [IsTopologicalGroup Q₃]
    (R : DescentDiagram Q₁ Q₂ Q₃) (qInf : U →* R.Infinity)
    (ω₁ : Q₁ →ₜ* ℂˣ) (ω₂ : Q₂ →ₜ* ℂˣ), R.Compatible ω₁ ω₂ 1 →
    ∀ (W : Type u) (B : Tests.{v,w}) (Y : D → DescentTerm B) (base : DescentTerm B)
      (C : ∀ d, (Y d).Comparison W base) (r : D → Q₁ × Q₂ × Q₃),
    base.M.Determines →
    (∀ d, qInf (e d) = R.project (r d)) →
    (∀ d, ω₁ (r d).1 = (C d).i * (C d).outside.i) →
    (∀ d, ω₂ (r d).2.1 = (C d).g * (C d).outside.g) →
    ∃! η : R.Infinity →ₜ* ℂˣ,
      (∀ x, η (R.project x) = ω₁ x.1 * ω₂ x.2.1) ∧
      (∀ d, (Y d).value = (↑(η (qInf (e d)))⁻¹ : ℂ) • base.value) ∧
      (∑ d, (Y d).value) = (∑ t, (↑(η (qInf t))⁻¹ : ℂ)) • base.value ∧
      (η.toMonoidHom.comp qInf ≠ 1 → ∑ d, (Y d).value = 0)

end Langlands.Stabilization.Descent
