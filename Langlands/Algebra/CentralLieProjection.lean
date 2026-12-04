import Langlands.Algebra.LieCasimir

/-! # Enveloping centres under Lie algebra maps that change only central directions -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Algebra.LieCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [Field R] {L : Type*} [LieRing L] [LieAlgebra R L]

local notation "U" => UniversalEnvelopingAlgebra R L
local notation "ι" => UniversalEnvelopingAlgebra.ι R (L := L)

private theorem mem_center_of_commutes_generators {z : U}
    (h : ∀ X : L, Commute (ι X) z) : z ∈ Subalgebra.center R U := by
  have hle : Algebra.adjoin R (Set.range ι) ≤ Subalgebra.centralizer R {z} := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨X, rfl⟩
    exact (Subalgebra.mem_centralizer_iff R).mpr (by
      intro a ha
      obtain rfl := Set.mem_singleton_iff.mp ha
      exact (h X).eq.symm)
  rw [enveloping_adjoin_range] at hle
  refine Subalgebra.mem_center_iff.mpr fun a => ?_
  exact ((Subalgebra.mem_centralizer_iff R).mp (hle (show a ∈ (⊤ : Subalgebra R U) from trivial))
    z (Set.mem_singleton z)).symm

/-- A central Lie element gives a central element of the enveloping algebra. -/
theorem ι_mem_center_of_lie_eq_zero (X : L) (hX : ∀ Y : L, ⁅Y, X⁆ = 0) :
    ι X ∈ Subalgebra.center R U := by
  apply mem_center_of_commutes_generators
  intro Y
  apply sub_eq_zero.mp
  rw [← LieRing.of_associative_ring_bracket, ← LieHom.map_lie, hX, map_zero]

/-- An endomorphism that changes each Lie element by a central element takes the
enveloping centre into itself under its canonical lift. -/
theorem lift_lieProjection_mem_center (p : L →ₗ⁅R⁆ L)
    (hp : ∀ X Y : L, ⁅Y, X - p X⁆ = 0) {z : U} (hz : z ∈ Subalgebra.center R U) :
    UniversalEnvelopingAlgebra.lift R ((ι).comp p) z ∈ Subalgebra.center R U := by
  let F : U →ₐ[R] U := UniversalEnvelopingAlgebra.lift R ((ι).comp p)
  apply mem_center_of_commutes_generators
  intro X
  have h₁ : Commute (ι (p X)) (F z) := by
    have h := congrArg F ((Subalgebra.mem_center_iff.mp hz) (ι X))
    rw [map_mul, map_mul, show F (ι X) = ι (p X) from
      UniversalEnvelopingAlgebra.lift_ι_apply _ _ _] at h
    exact h
  have h₂ : Commute (ι (X - p X)) (F z) :=
    ((Subalgebra.mem_center_iff.mp (ι_mem_center_of_lie_eq_zero _ (hp X))) (F z)).symm
  rw [show ι X = ι (p X) + ι (X - p X) by
    rw [← map_add]
    congr 1
    abel]
  exact h₁.add_left h₂

/-- The lift restricted to the enveloping centre. -/
def liftLieProjectionCenter (p : L →ₗ⁅R⁆ L) (hp : ∀ X Y : L, ⁅Y, X - p X⁆ = 0) :
    Subalgebra.center R U →ₐ[R] Subalgebra.center R U :=
  ((UniversalEnvelopingAlgebra.lift R ((ι).comp p)).comp
    (Subalgebra.center R U).val).codRestrict (Subalgebra.center R U)
      (fun z => lift_lieProjection_mem_center p hp z.property)

end Langlands.Algebra.LieCasimir
