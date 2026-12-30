import Langlands.Endoscopy.Classification.AuxiliarySelectors

/-! # Selection of supplementary signed packet factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Provisional
open Packet
open scoped Classical
set_option autoImplicit false

universe a l t o

/-- Pairings are pulled back to the global group. The selected occurrence at
one place has a unique label in that packet and coefficient one. -/
structure SupplementaryFamily (G : Type*) [AddCommGroup G] where
  V : Type a
  [places : Fintype V]
  Label : V → Type l
  Test : V → Type t
  packet : ∀ v, PairedPacket.{l,_,o} (Label v) G
  theta : ∀ v, Label v → Test v → ℂ
  independent : ∀ v, LinearIndependent ℂ (theta v)
  scalar : ∀ v, (packet v).Occ → ℂ
  chosen : ∀ v, (packet v).Occ
  unique : ∀ v k, (packet v).label k = (packet v).label (chosen v) → k = chosen v
  positive : ∀ v, scalar v (chosen v) = 1

attribute [instance] SupplementaryFamily.places

namespace SupplementaryFamily
variable {G : Type*} [AddCommGroup G] (S : SupplementaryFamily G)

abbrev Tuple := ∀ v, S.Label v
abbrev Tests := ∀ v, S.Test v
abbrev Members := ∀ v, (S.packet v).Occ

def label (k : S.Members) : S.Tuple := fun v => (S.packet v).label (k v)

def trace (a : S.Tuple) (t : S.Tests) : ℂ := ∏ v, S.theta v (a v) (t v)

def character : AddChar G ℂ := ∏ v, (S.packet v).pairing (S.chosen v)

def coefficient (v : S.V) (k : (S.packet v).Occ) (y : G) : ℂ :=
  S.scalar v k * (S.packet v).pairing k y

def value (y : G) (t : S.Tests) : ℂ :=
  ∏ v, ∑ k, S.coefficient v k y * S.theta v ((S.packet v).label k) (t v)

/-- Twisting at each place keeps all labels and traces and makes the
selected character trivial there. -/
def normalized : AuxiliaryFamily G where
  V := S.V
  Label := S.Label
  Test := S.Test
  packet v := { S.packet v with
    pairing := fun k => (S.packet v).pairing k * ((S.packet v).pairing (S.chosen v))⁻¹ }
  theta := S.theta
  independent := S.independent
  chosen := S.chosen
  unique := S.unique
  trivial y := by simp

theorem expansion (y : G) : S.value y =
    ∑ k : S.Members, (∏ v, S.coefficient v (k v) y) • S.trace (S.label k) := by
  funext t
  unfold value
  rw [Fintype.prod_sum]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, trace, label, Finset.prod_mul_distrib]

theorem label_eq_iff (k : S.Members) : S.label k = S.label S.chosen ↔ k = S.chosen := by
  exact ⟨fun h => funext fun v => S.unique v (k v) (congrFun h v), congrArg S.label⟩

/-- The same functional on all supplementary tests projects ordinary traces
onto one label and recovers the full chosen character in the packet product. -/
theorem selector : ∃ D : (S.Tests → ℂ) →ₗ[ℂ] ℂ,
    (∀ a, D (S.trace a) = if a = S.label S.chosen then 1 else 0) ∧
    ∀ y, D (S.value y) = S.character y := by
  obtain ⟨d,hd,_⟩ := S.normalized.selector
  let D : (S.Tests → ℂ) →ₗ[ℂ] ℂ := d
  have he : ∀ a, D (S.trace a) = if a = S.label S.chosen then 1 else 0 := hd
  refine ⟨D, he, fun y => ?_⟩
  rw [S.expansion, map_sum, Finset.sum_eq_single_of_mem S.chosen (Finset.mem_univ _)]
  · simp only [map_smul, he, ite_true, smul_eq_mul, mul_one, coefficient, S.positive, one_mul,
      character, AddChar.prod_apply]
  · intro k _ hk
    rw [map_smul, he, ite_eq_right (mt (S.label_eq_iff k).mp hk), smul_zero]

end SupplementaryFamily
end Langlands.Endoscopy.Classification.PacketTable.Provisional
