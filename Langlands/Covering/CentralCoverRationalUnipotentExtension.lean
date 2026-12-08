import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.Group
import Mathlib.Topology.Algebra.Group.Subgroup

/-! # Measurable extension from lifted rational translates

Compatible homomorphisms on two subgroups give an unambiguous lift of a product
with one factor in each subgroup. Countably many translates of a closed subgroup
allow measurable evaluation of the lifted products on the projection group. -/

noncomputable section

universe u v

open Set

set_option autoImplicit false

namespace Langlands.Covering.CentralCover

/-- Measurable extension of a continuous function on lifted products. The extension
preserves each left invariance coming from the countable subgroup. -/
def RationalUnipotentExtensionStatement : Prop :=
  ∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (Γ N : Subgroup H) [Countable Γ],
    IsClosed (N : Set H) →
    ∀ (σ : Γ →* E) (j : N →* E), Continuous j →
      (∀ n : N, ∀ hn : n.val ∈ Γ, j n = σ ⟨n.val, hn⟩) →
    ∀ (Φ : E → ℂ), Continuous Φ → ∀ e : E,
      ∃ ψ : H → ℂ, Measurable ψ ∧
        (∀ (a : Γ) (n : N), ψ (a.val * n.val) = Φ (σ a * j n * e)) ∧
        ∀ a : Γ, (∀ x : E, Φ (σ a * x) = Φ x) → ∀ x : H, ψ (a.val * x) = ψ x

theorem rationalUnipotentExtension : RationalUnipotentExtensionStatement.{u, v} := by
  intro H _ _ _ _ _ E _ _ _ Γ N _ hN σ j hj hcompat Φ hΦ e
  classical
  let piece (a : Γ) : Set H := {x | a.val⁻¹ * x ∈ N}
  have hpiece (a : Γ) : MeasurableSet (piece a) :=
    hN.measurableSet.preimage (continuous_const.mul continuous_id).measurable
  let nOf (a : Γ) (x : piece a) : N := ⟨a.val⁻¹ * x.val, x.property⟩
  have hrep {a : Γ} {x : H} (hx : x ∈ piece a) : a.val * (nOf a ⟨x, hx⟩).val = x :=
    mul_inv_cancel_left _ _
  let eval (a : Γ) (x : piece a) : ℂ := Φ (σ a * j (nOf a x) * e)
  have heval (a : Γ) : Measurable (eval a) := by
    have hn : Continuous (nOf a) := (continuous_const.mul continuous_subtype_val).subtype_mk _
    exact (hΦ.comp ((continuous_const.mul (hj.comp hn)).mul continuous_const)).measurable
  have hagree (a b : Γ) (x : H) (ha : x ∈ piece a) (hb : x ∈ piece b) :
      eval a ⟨x, ha⟩ = eval b ⟨x, hb⟩ := by
    let n := nOf a ⟨x, ha⟩
    let m := nOf b ⟨x, hb⟩
    let delta := b⁻¹ * a
    let eta := m * n⁻¹
    have hdelta : delta.val = eta.val := by
      change b.val⁻¹ * a.val = m.val * n.val⁻¹
      calc
        _ = b.val⁻¹ * (a.val * n.val) * n.val⁻¹ := by group
        _ = b.val⁻¹ * (b.val * m.val) * n.val⁻¹ := by rw [hrep ha, hrep hb]
        _ = _ := by group
    have heta : j eta = σ delta := by
      have hη : eta.val ∈ Γ := hdelta ▸ delta.property
      exact (hcompat eta hη).trans (congrArg σ (Subtype.ext hdelta.symm))
    have hmul : a = b * delta := by simp [delta]
    have hrad : eta * n = m := by simp [eta]
    change Φ (σ a * j n * e) = Φ (σ b * j m * e)
    rw [hmul, map_mul, mul_assoc (σ b), ← heta, ← map_mul, hrad]
  let S := ⋃ a, piece a
  let joined : S → ℂ := iUnionLift piece eval hagree S Subset.rfl
  have hjoined : Measurable joined := measurable_iUnionLift hagree Subset.rfl hpiece heval
  let ψ (x : H) : ℂ := if hx : x ∈ S then joined ⟨x, hx⟩ else 0
  have hmψ : Measurable ψ :=
    hjoined.dite measurable_const (MeasurableSet.iUnion hpiece)
  have hvalue (a : Γ) (n : N) : ψ (a.val * n.val) = Φ (σ a * j n * e) := by
    have hx : a.val * n.val ∈ piece a := by
      change a.val⁻¹ * (a.val * n.val) ∈ N
      rw [inv_mul_cancel_left]
      exact n.property
    have hxS : a.val * n.val ∈ S := mem_iUnion.mpr ⟨a, hx⟩
    simp only [ψ, dite_eq_left hxS, joined]
    rw [iUnionLift_mk (⟨a.val * n.val, hx⟩ : piece a) hxS]
    have hn : nOf a ⟨a.val * n.val, hx⟩ = n := Subtype.ext (inv_mul_cancel_left _ _)
    simp only [eval, hn]
  refine ⟨ψ, hmψ, hvalue, fun a hinv x => ?_⟩
  by_cases hx : x ∈ S
  · obtain ⟨b, hb⟩ := mem_iUnion.mp hx
    let n := nOf b ⟨x, hb⟩
    have hx' : x = b.val * n.val := (hrep hb).symm
    rw [hx', ← mul_assoc, ← Subgroup.coe_mul, hvalue, hvalue, map_mul]
    simpa only [mul_assoc] using hinv (σ b * j n * e)
  · have hx' : a.val * x ∉ S := by
      intro hx'
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx'
      apply hx
      refine mem_iUnion.mpr ⟨a⁻¹ * b, ?_⟩
      change (a.val⁻¹ * b.val)⁻¹ * x ∈ N
      rw [show (a.val⁻¹ * b.val)⁻¹ * x = b.val⁻¹ * (a.val * x) by group]
      exact hb
    simp only [ψ, dite_eq_right hx, dite_eq_right hx']

end Langlands.Covering.CentralCover
