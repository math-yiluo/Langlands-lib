import Langlands.Algebra.FiniteUnitNorm
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! # Unit Hilbert 90 over products of local rings -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra

variable {J : Type*} (R : J → Type*) [∀ j, CommRing (R j)] [∀ j, IsLocalRing (R j)]

set_option quotPrecheck false in
local notation "A" => (∀ j, R j)
set_option quotPrecheck false in
local notation "k" => (∀ j, IsLocalRing.ResidueField (R j))

/-- The product of the residue maps of a family of local rings. -/
def productLocalResidueMap : A →+* k :=
  RingHom.pi fun j => (IsLocalRing.residue (R j)).comp (Pi.evalRingHom R j)

theorem productLocalResidueMap_surjective : Function.Surjective (productLocalResidueMap R) := by
  intro x
  choose y hy using fun j => IsLocalRing.residue_surjective (x j)
  exact ⟨y, funext hy⟩

theorem isUnit_productLocalResidueMap_iff (x : A) :
    IsUnit (productLocalResidueMap R x) ↔ IsUnit x := by
  constructor
  · intro hx
    exact Pi.isUnit_iff.mpr fun j =>
      (IsLocalRing.residue_ne_zero_iff_isUnit (x j)).mp (hx.apply j).ne_zero
  · exact IsUnit.map _

theorem ker_productLocalResidueMap :
    RingHom.ker (productLocalResidueMap R) = (⊥ : Ideal A).jacobson := by
  ext x
  constructor
  · intro hx
    have hzero := RingHom.mem_ker.mp hx
    apply Ideal.mem_jacobson_bot.mpr
    intro y
    apply (isUnit_productLocalResidueMap_iff R _).mp
    rw [map_add, map_mul, hzero, zero_mul, map_one, zero_add]
    exact isUnit_one
  · intro hx
    apply RingHom.mem_ker.mpr
    funext j
    let f := (IsLocalRing.residue (R j)).comp (Pi.evalRingHom R j)
    have hsurj : Function.Surjective f :=
      IsLocalRing.residue_surjective.comp (Function.surjective_eval j)
    have hmax := RingHom.ker_isMaximal_of_surjective f hsurj
    have hle : (⊥ : Ideal A).jacobson ≤ RingHom.ker f := sInf_le ⟨bot_le, hmax⟩
    exact RingHom.mem_ker.mp (hle hx)

variable [Finite J] [∀ j, Finite (IsLocalRing.ResidueField (R j))]

/-- An involution of a finite product of local rings with finite residue fields
admits Artin's unit construction when a unit coefficient difference exists. -/
theorem exists_isUnit_add_mul_map_of_productLocal (s : A ≃+* A)
    (hs : Function.Involutive s) {τ : A} (hτ : IsUnit (τ - s τ)) {w : A} (hw : IsUnit w) :
    ∃ y : A, IsUnit (y + w * s y) := by
  let q := productLocalResidueMap R
  let I := RingHom.ker q
  have hI : ∀ x ∈ I, s x ∈ I := by
    rw [show I = (⊥ : Ideal A).jacobson from ker_productLocalResidueMap R]
    intro x hx
    apply Ideal.mem_jacobson_bot.mpr
    intro y
    have hu := (Ideal.mem_jacobson_bot.mp hx (s y)).map s.toRingHom
    rw [map_add, map_mul, map_one] at hu
    change IsUnit (s x * s (s y) + 1) at hu
    rwa [hs] at hu
  let e := q.quotientKerEquivOfSurjective (productLocalResidueMap_surjective R)
  let : Finite (A ⧸ I) := Finite.of_equiv _ e.symm.toEquiv
  let sq := quotientInvolution s I hs hI
  let mk := Ideal.Quotient.mk I
  have hτq : IsUnit (mk τ - sq (mk τ)) := by
    rw [show sq (mk τ) = mk (s τ) from quotientInvolution_mk s I hs hI τ, ← map_sub]
    exact hτ.map mk
  obtain ⟨z, hz⟩ := exists_isUnit_add_mul_map sq
    (quotientInvolution_involutive s I hs hI) hτq (hw.map mk)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hy : IsUnit (mk (y + w * s y)) := by
    rw [map_add, map_mul, ← quotientInvolution_mk s I hs hI]
    exact hz
  refine ⟨y, (isUnit_productLocalResidueMap_iff R _).mp ?_⟩
  exact hy.map e.toRingHom

end Langlands.Algebra
