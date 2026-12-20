import Langlands.Endoscopy.Weighted.OrbitalGerm
import Mathlib.RepresentationTheory.Invariants

noncomputable section
open Filter
namespace Langlands.Endoscopy.SimultaneousTransfer
open Weighted.OrbitalGerm

universe u v w

/-- Descent data at two labels for the same rational class must agree.
The spaces may already incorporate cuspidality and stabilizer conditions. -/
structure RepeatedClasses (Y : Type w) (A : Y → Tests.{u,v}) where
  same : Y → Y → Prop
  transport : ∀ y z, same y z → (A y).Q ≃ₗ[ℂ] (A z).Q
  hat : ∀ y, Module.End ℂ (A y).Q
  gamma : Y → ℂˣ
  equal : ∀ y z, same y z → gamma y = gamma z
  commute : ∀ y z (h : same y z) x, transport y z h (hat y x) = hat z (transport y z h x)

namespace RepeatedClasses
variable {Y : Type w} {A : Y → Tests.{u,v}} (P : RepeatedClasses Y A)

def compatible : Submodule ℂ (∀ y, (A y).Q) where
  carrier := {a | ∀ y z (h : P.same y z), P.transport y z h (a y) = a z}
  zero_mem' := fun _ _ _ => map_zero _
  add_mem' := fun hx hy i j h => (map_add _ _ _).trans (congrArg₂ (· + ·) (hx i j h) (hy i j h))
  smul_mem' := fun c _ hx i j h => (map_smul _ _ _).trans (congrArg (c • ·) (hx i j h))

theorem preserve (a : ∀ y, (A y).Q) (ha : a ∈ P.compatible) :
    (fun y => (P.gamma y : ℂ) • P.hat y (a y)) ∈ P.compatible := by
  intro y z h
  rw [map_smul, P.commute, ha y z h, P.equal y z h]

end RepeatedClasses

/-- Finite action on a stable orbital quotient with a local filter and a
Fourier operator, possibly including restriction to a neighborhood. -/
structure GermAction (B : Tests.{u,v}) where
  H : Type w
  [group : Group H]
  [finite : Fintype H]
  action : Representation ℂ H B.Q
  near : Filter B.Index
  hat : Module.End ℂ B.Q
  regular : Submodule ℂ B.Q
  stable : ∀ h, ∀ b ∈ regular, action h b ∈ regular
  zeroGerm : ∀ h, ∀ b ∈ vanishing B near, action h b ∈ vanishing B near
  commute : ∀ h b, hat (action h b) = action h (hat b)

attribute [instance] GermAction.group GermAction.finite

namespace GermAction
variable {B : Tests.{u,v}} (P : GermAction.{u,v,w} B)

abbrev germ : B.Q →ₗ[ℂ] LocalTests B P.near := (vanishing B P.near).mkQ

def regularFixed : Submodule ℂ B.Q := P.regular ⊓ P.action.invariants

theorem germ_zero (x : B.Q) : P.germ x = 0 ↔ ∀ᶠ j in P.near, B.eval j x = 0 :=
  Submodule.Quotient.mk_eq_zero _

theorem approximate (x : B.Q) (hx : x ∈ P.action.invariants)
    (existsRegular : ∃ b ∈ P.regular, P.germ (P.hat b) = P.germ x) :
    ∃ b ∈ P.regularFixed, P.germ (P.hat b) = P.germ x := by
  obtain ⟨b, hb, h⟩ := existsRegular
  let : Invertible (Fintype.card P.H : ℂ) := invertibleOfNonzero (by exact_mod_cast Fintype.card_ne_zero)
  have formula (v : B.Q) : P.action.averageMap v =
      ⅟(Fintype.card P.H : ℂ) • ∑ g : P.H, P.action g v := by
    simp [Representation.averageMap, GroupAlgebra.average, map_sum]
  refine ⟨P.action.averageMap b, ⟨?_, P.action.averageMap_invariant b⟩, ?_⟩
  · rw [formula]
    exact P.regular.smul_mem _ (P.regular.sum_mem fun g _ => P.stable g b hb)
  · have hz : P.hat b - x ∈ vanishing B P.near := by
      apply (P.germ_zero _).mp
      rw [map_sub, h, sub_self]
    have row (g : P.H) : P.germ (P.hat (P.action g b)) = P.germ (P.action g x) := by
      have hzero := (P.germ_zero _).mpr (P.zeroGerm g _ hz)
      rw [map_sub, map_sub, ← P.commute] at hzero
      exact sub_eq_zero.mp hzero
    calc
      _ = P.germ (P.action.averageMap x) := by
        simp only [formula, map_smul, map_sum, row]
      _ = _ := congrArg P.germ (P.action.averageMap_id x hx)

end GermAction
end Langlands.Endoscopy.SimultaneousTransfer
