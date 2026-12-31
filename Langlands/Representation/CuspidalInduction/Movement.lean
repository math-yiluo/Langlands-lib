import Langlands.Representation.CuspidalInduction.Depth

noncomputable section
namespace CuspidalInduction
universe uk
variable {κ : Type uk} [Field κ]
open Langlands
universe u v
variable {G : Type u} [Group G] {K J L H U Q U' Q' : Subgroup G}
    {W : Type v} [AddCommGroup W] [Module κ W] {ρ : Representation κ G W}

def MovesGroup (g : G) (K J : Subgroup G) : Prop := ∀ k, k ∈ K ↔ g*k*g⁻¹ ∈ J

namespace MovesGroup
variable {g : G}

theorem inf (h : MovesGroup g K J) (k : MovesGroup g U Q) :
    MovesGroup g (K ⊓ U) (J ⊓ Q) := fun a => and_congr (h a) (k a)

theorem inv (h : MovesGroup g K J) : MovesGroup g⁻¹ J K := by
  intro a
  simpa [mul_assoc] using (h (g⁻¹*a*g)).symm

theorem mul {m : G} (f : MovesGroup m J L) (h : MovesGroup g K J) :
    MovesGroup (m*g) K L := by
  intro k
  simpa only [mul_inv_rev,mul_assoc] using (h k).trans (f _)

theorem fixed (h : MovesGroup g K J) {v : W} (hv : v ∈ fixedVectors ρ K) :
    ρ g v ∈ fixedVectors ρ J := by
  intro j
  have hit : g⁻¹*j.val*g ∈ K := (h _).mpr (by simp [mul_assoc])
  have e := congrArg (ρ g) (show ρ (g⁻¹*j.val*g) v = v from hv ⟨_,hit⟩)
  rw [← Module.End.mul_apply,← map_mul,show g*(g⁻¹*j.val*g) = j.val*g by simp [mul_assoc],
    map_mul,Module.End.mul_apply] at e
  exact e

end MovesGroup
end CuspidalInduction
