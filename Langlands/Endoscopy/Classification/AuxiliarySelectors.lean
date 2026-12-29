import Langlands.Endoscopy.Classification.ProvisionalPacket
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Extracting a multiplicity-one auxiliary tuple from product tests -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Provisional
open Packet
open scoped Classical

universe a l t o

/-- Auxiliary packets with pairings pulled back to a common component group.
The chosen tuple need only have trivial total character. -/
structure AuxiliaryFamily (H : Type*) [AddCommGroup H] where
  V : Type a
  [places : Fintype V]
  Label : V → Type l
  Test : V → Type t
  packet : ∀ v, PairedPacket.{l,_,o} (Label v) H
  theta : ∀ v, Label v → Test v → ℂ
  independent : ∀ v, LinearIndependent ℂ (theta v)
  chosen : ∀ v, (packet v).Occ
  unique : ∀ v k, (packet v).label k = (packet v).label (chosen v) → k = chosen v
  trivial : ∀ b : H, ∏ v, (packet v).pairing (chosen v) b = 1

attribute [instance] AuxiliaryFamily.places

namespace AuxiliaryFamily

private theorem coordinate {I T : Type*} {θ : I → T → ℂ}
    (h : LinearIndependent ℂ θ) (a : I) :
    ∃ d : (T → ℂ) →ₗ[ℂ] ℂ, ∀ i, d (θ i) = if i = a then 1 else 0 := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ (linearIndependent_iff_ker.mp h)
  refine ⟨(Finsupp.lapply a).comp g, fun i ↦ ?_⟩
  have hi := DFunLike.congr_fun hg (Finsupp.single i 1)
  simp only [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul,
    LinearMap.id_apply] at hi
  simp only [LinearMap.comp_apply, Finsupp.lapply_apply, hi, Finsupp.single_apply]

section Product
variable {V : Type*} {T : V → Type*}

private def applyAt (v : V) (d : (T v → ℂ) →ₗ[ℂ] ℂ) :
    ((∀ w, T w) → ℂ) →ₗ[ℂ] ((∀ w, T w) → ℂ) where
  toFun F t := d (fun z ↦ F (Function.update t v z))
  map_add' F G := by
    funext t
    exact d.map_add (fun z ↦ F (Function.update t v z)) (fun z ↦ G (Function.update t v z))
  map_smul' c F := by
    funext t
    exact d.map_smul c (fun z ↦ F (Function.update t v z))

private theorem product_functional (t₀ : ∀ v, T v) (d : ∀ v, (T v → ℂ) →ₗ[ℂ] ℂ)
    (s : Finset V) :
    ∃ D : ((∀ v, T v) → ℂ) →ₗ[ℂ] ℂ,
      ∀ F : ∀ v, T v → ℂ, D (fun t ↦ ∏ v ∈ s, F v (t v)) = ∏ v ∈ s, d v (F v) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨LinearMap.proj t₀, fun F ↦ ?_⟩
    simp
  | @insert v s hv ih =>
    obtain ⟨D, hD⟩ := ih
    refine ⟨D.comp (applyAt v (d v)), fun F ↦ ?_⟩
    have he : applyAt v (d v) (fun t ↦ ∏ w ∈ insert v s, F w (t w)) =
        d v (F v) • (fun t ↦ ∏ w ∈ s, F w (t w)) := by
      funext t
      change d v (fun z ↦ ∏ w ∈ insert v s, F w (Function.update t v z w)) =
        d v (F v) * ∏ w ∈ s, F w (t w)
      have hu : (fun z ↦ ∏ w ∈ insert v s, F w (Function.update t v z w)) =
          (∏ w ∈ s, F w (t w)) • F v := by
        funext z
        rw [Finset.prod_insert hv, Function.update_self, Pi.smul_apply, smul_eq_mul, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun w hw ↦ ?_
        rw [Function.update_of_ne (show w ≠ v from fun h ↦ hv (h ▸ hw))]
      rw [hu, map_smul, smul_eq_mul, mul_comm]
    rw [LinearMap.comp_apply, he, map_smul, hD F, smul_eq_mul, Finset.prod_insert hv]

end Product

variable {H : Type*} [AddCommGroup H] (U : AuxiliaryFamily H)

abbrev Tuple := ∀ v, U.Label v
abbrev Tests := ∀ v, U.Test v

def selected : U.Tuple := fun v ↦ (U.packet v).label (U.chosen v)

def trace (a : U.Tuple) (t : U.Tests) : ℂ := ∏ v, U.theta v (a v) (t v)

def localValue (v : U.V) (b : H) : U.Test v → ℂ :=
  ∑ k, (U.packet v).pairing k b • U.theta v ((U.packet v).label k)

def value (b : H) (t : U.Tests) : ℂ := ∏ v, U.localValue v b (t v)

/-- One functional simultaneously extracts the selected spectral tuple and
removes the auxiliary packet factors, for every component. -/
theorem selector : ∃ D : (U.Tests → ℂ) →ₗ[ℂ] ℂ,
    (∀ a, D (U.trace a) = if a = U.selected then 1 else 0) ∧ ∀ b, D (U.value b) = 1 := by
  choose d hd using fun v ↦ coordinate (U.independent v) (U.selected v)
  have hn (v : U.V) : Nonempty (U.Test v) := by
    by_contra h
    apply (U.independent v).ne_zero (U.selected v)
    funext t
    exact (h ⟨t⟩).elim
  obtain ⟨D, hD⟩ := product_functional (fun v ↦ Classical.choice (hn v)) d Finset.univ
  refine ⟨D, fun a ↦ ?_, fun b ↦ ?_⟩
  · unfold trace
    rw [hD (fun v ↦ U.theta v (a v))]
    split
    · subst a
      simp [hd]
    · rename_i h
      obtain ⟨v, hv⟩ := Function.ne_iff.mp h
      exact Finset.prod_eq_zero (Finset.mem_univ v) (by rw [hd, ite_eq_right hv])
  · unfold value
    rw [hD (fun v ↦ U.localValue v b), ← U.trivial b]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [localValue, map_sum, Finset.sum_eq_single_of_mem (U.chosen v) (Finset.mem_univ _)]
    · rw [map_smul, hd, ite_eq_left (show (U.packet v).label (U.chosen v) = U.selected v from rfl),
        smul_eq_mul, mul_one]
    · intro k _ hk
      have hne : (U.packet v).label k ≠ U.selected v := fun h ↦ hk (U.unique v k h)
      rw [map_smul, hd, ite_eq_right hne, smul_zero]

end AuxiliaryFamily
end Langlands.Endoscopy.Classification.PacketTable.Provisional
