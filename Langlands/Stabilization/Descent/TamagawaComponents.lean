import Langlands.Stabilization.TwistedElliptic.TotalZero
import Langlands.Endoscopy.LocalDuality.Components
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Components of the fixed dual kernel via logarithms -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Langlands.Endoscopy.LocalDuality Additive

universe u v w

namespace Tamagawa

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
  (D : CoeffComplex Γ) (U V : Type v)
  [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Real logarithm spaces of the two complex tori and their period lattices.
`F` is the map on logarithms induced by the torus morphism. -/
structure LogDiagram where
  i : Additive D.B →+ U
  j : Additive D.C →+ V
  injI : Function.Injective i
  injJ : Function.Injective j
  discreteI : DiscreteTopology i.range
  discreteJ : DiscreteTopology j.range
  a : Γ →* (U →L[ℝ] U)
  b : Γ →* (V →L[ℝ] V)
  loc : IsLocallyConstant a
  F : U →L[ℝ] V
  actI : ∀ σ y, i (ofMul (D.β σ y)) = a σ (i (ofMul y))
  actJ : ∀ σ z, j (ofMul (D.γ σ z)) = b σ (j (ofMul z))
  square : ∀ y, j (ofMul (D.g y)) = F (i (ofMul y))
  intertwine : ∀ σ x, F (a σ x) = b σ (F x)

namespace LogDiagram

variable {D U V} (L : LogDiagram D U V)

/-- Logarithms whose exponential belongs to the invariant kernel. -/
def logs : AddSubgroup U where
  carrier := {x | (∀ σ, L.a σ x - x ∈ L.i.range) ∧ L.F x ∈ L.j.range}
  zero_mem' := ⟨fun σ => by simp, by simp⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨fun σ => ?_, by rw [map_add]; exact add_mem hx' hy'⟩
    rw [map_add, add_sub_add_comm]
    exact add_mem (hx σ) (hy σ)
  neg_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨fun σ => ?_, by rw [map_neg]; exact neg_mem hx'⟩
    rw [map_neg, neg_sub_neg, ← neg_sub]
    exact neg_mem (hx σ)

/-- The equations relating a logarithm to the middle and last terms of a cocycle. -/
def Represents (x : L.logs) (z : D.cycles) : Prop :=
  (∀ σ, L.i (ofMul (z.val.2.1 σ)) = L.a σ x.val - x.val) ∧
    L.j (ofMul z.val.2.2) = L.F x.val

end LogDiagram
end Tamagawa

open Tamagawa

/-- In the exponential presentation of the dual kernel, surjectivity on
invariant logarithm spaces gives the component isomorphism of VII.7.14(3). -/
def TamagawaComponentsStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ]
    (D : CoeffComplex Γ) [Subsingleton D.A] (U V : Type v)
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : LogDiagram D U V) (M : Type w) [AddCommGroup M] (ρ : Representation ℤ Γ M)
    (p : L.logs →+ Additive (fixedDual ρ)),
    (∀ v, (∀ σ, L.b σ v = v) → ∃ u, (∀ σ, L.a σ u = u) ∧ L.F u = v) →
    Function.Surjective p → Continuous p → IsOpenMap p →
    (∀ x, p x = 0 ↔ x.val ∈ L.i.range) →
    ∃ e : D.H0 ≃* Components ρ, ∀ x z, L.Represents x z →
      e (D.classOf z) = component ρ (p x).toMul

end Langlands.Stabilization.Descent
