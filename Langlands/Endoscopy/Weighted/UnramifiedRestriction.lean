import Langlands.Endoscopy.Weighted.UnramifiedCoordinates
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Restriction to an unramified stage and actions on its series -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open LocalGalois.Separable Galois.FiniteField

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
local notation "Ω" => SeparableClosure F

namespace PrimeDescent.UnramifiedStage
variable (Q : UnramifiedStage F)

/-- The finite unramified quotient given by restriction to the chosen stage. -/
def galoisQuotient : UnramifiedQuotient F Gal(Q.K/F) where
  proj := AlgEquiv.restrictNormalHom Q.K
  surj := AlgEquiv.restrictNormalHom_surjective _
  open_ker := by
    rw [IntermediateField.restrictNormalHom_ker]
    exact (InfiniteGalois.isOpen_iff_finite _).mpr inferInstance
  inertia := by
    rw [IntermediateField.restrictNormalHom_ker]
    intro σ hσ
    exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun x hx =>
      (mem_inertiaFixedField_iff F x).mp (Q.le_inertia hx) σ hσ

theorem covers_galoisQuotient : Q.Covers Q.galoisQuotient := by
  unfold Covers
  change IntermediateField.fixedField (AlgEquiv.restrictNormalHom Q.K : Gal(Ω/F) →* _).ker ≤ _
  rw [IntermediateField.restrictNormalHom_ker, InfiniteGalois.fixedField_fixingSubgroup]

end PrimeDescent.UnramifiedStage

namespace UnramifiedSeries
variable {Γ : Type*} [Group Γ] [Finite Γ] {π : UnramifiedQuotient F Γ}
  {k L : Type*} [Field k] [Finite k] [Field L] [Finite L] [Algebra k L] [Algebra k (SeparableClosure F)]
  (E : UnramifiedSeries π k L) {G : Type*} [Group G]

theorem generates (x : Γ) : x ∈ Subgroup.zpowers (π.proj E.fr) := by
  obtain ⟨τ, rfl⟩ := π.surj x
  obtain ⟨m, hm, _⟩ := E.powers τ
  exact mem_powers_iff_mem_zpowers.mp ⟨m, hm.symm⟩

/-- Map out of the finite Galois quotient with a prescribed value on Frobenius. -/
def frobeniusHom (g : G) (h : orderOf g ∣ Nat.card Γ) : Γ →* G :=
  monoidHomOfForallMemZpowers E.generates (h.trans (orderOf_eq_card_of_forall_mem_zpowers
    E.generates).symm.dvd)

theorem frobeniusHom_apply (g : G) (h : orderOf g ∣ Nat.card Γ) :
    E.frobeniusHom g h (π.proj E.fr) = g :=
  monoidHomOfForallMemZpowers_apply_gen _ _

/-- Equivariance for Frobenius on the coefficients implies equivariance of the embedded
series under the absolute Galois group. -/
theorem equivariant {A : Type*} [MulAction G A] (g : G) (h : orderOf g ∣ Nat.card Γ)
    (f : A → PowerSeries L)
    (hf : ∀ a, f (g • a) = PowerSeries.map (arithmetic k L).toRingHom (f a))
    (τ : Gal(Ω/F)) (a : A) :
    τ (E.embed (f a)) = E.embed (f (E.frobeniusHom g h (π.proj τ) • a)) := by
  obtain ⟨m, hm, he⟩ := E.powers τ
  rw [he, hm, map_pow, E.frobeniusHom_apply]
  clear hm he
  induction m generalizing a with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ m ih => rw [pow_succ, pow_succ, AlgEquiv.mul_apply, E.frobenius, ← hf, ih, mul_smul]

end UnramifiedSeries
end Langlands.Endoscopy.Weighted
