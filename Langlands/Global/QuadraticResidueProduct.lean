import Langlands.Global.QuadraticResidueVolume
import Langlands.Global.AdelicFunctoriality.IntermediateResidueProduct
import Langlands.Global.AdelicFunctoriality.FiniteComparisonReduction
import Mathlib.RingTheory.Ideal.Norm.RelNorm

noncomputable section

open NumberField IsDedekindDomain Function
open Langlands.GroupScheme.HermitianMatrix Langlands.GroupScheme.SU3Root
open scoped NumberField

set_option autoImplicit false

namespace Langlands.Global

open AdelicFunctoriality

universe u
variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (s : 𝓞 E ≃+* 𝓞 E) (hs : Involutive s)
  (hF : ∀ x : 𝓞 F, s (algebraMap (𝓞 F) (𝓞 E) x) = algebraMap (𝓞 F) (𝓞 E) x)

local notation "extIdeal" w:max => Ideal.map (algebraMap (𝓞 F) (𝓞 E)) (HeightOneSpectrum.asIdeal w)

variable (w : HeightOneSpectrum (𝓞 F))

omit [NumberField F] [NumberField E] in
include hF in
private theorem map_extended_prime : extIdeal w = (extIdeal w).map s.toRingHom := by
  have he : s.toRingHom.comp (algebraMap (𝓞 F) (𝓞 E)) = algebraMap (𝓞 F) (𝓞 E) :=
    RingHom.ext hF
  rw [Ideal.map_map, he]

/-- The involution induced on the quadratic residue algebra at a finite place. -/
def extendedPrimeInvolution : RingInvolution (𝓞 E ⧸ extIdeal w) where
  bar := Ideal.quotientEquiv _ _ s (map_extended_prime s hF w)
  involutive := by
    intro a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact congrArg (Ideal.Quotient.mk _) (hs x)

omit [NumberField F] [NumberField E] in
@[simp] theorem extendedPrimeInvolution_mk (x : 𝓞 E) :
    (extendedPrimeInvolution s hs hF w).bar (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (s x) := rfl

variable [Algebra.IsQuadraticExtension F E]

theorem normalizedFiniteGroupOrder_extendedPrime
    {τ : 𝓞 E ⧸ extIdeal w} (hτ : IsUnit (τ - (extendedPrimeInvolution s hs hF w).bar τ))
    {n : ℕ} (H : Form (extendedPrimeInvolution s hs hF w) (Fin (n + 1))) :
    normalizedFiniteGroupOrder (specialUnitarySubgroup H) w.asIdeal.absNorm ((n + 1) ^ 2 - 1) =
      specialUnitaryEulerVolume (n + 1) w.asIdeal.absNorm (quadraticResidueSign (𝓞 E ⧸ extIdeal w)) := by
  let k := 𝓞 F ⧸ w.asIdeal
  let A := 𝓞 E ⧸ extIdeal w
  let : Field k := Ideal.Quotient.field _
  have : Finite k := (Ideal.absNorm_ne_zero_iff w.asIdeal).mp (by
    rw [Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors]
    exact mem_nonZeroDivisors_of_ne_zero w.ne_bot)
  have hcard : Nat.card A = Nat.card k ^ 2 := by
    change (extIdeal w).absNorm = w.asIdeal.absNorm ^ 2
    rw [Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 F) F (𝓞 E) E,
      Algebra.IsQuadraticExtension.finrank_eq_two]
  have : Finite A := Nat.finite_of_card_ne_zero (by rw [hcard]; exact pow_ne_zero _ Nat.card_pos.ne')
  have : Nontrivial A := Finite.one_lt_card_iff_nontrivial.mp (by
    rw [hcard]
    exact one_lt_pow₀ (Finite.one_lt_card (α := k)) (by decide))
  let : Algebra k A := (Ideal.quotientMap (extIdeal w) (algebraMap (𝓞 F) (𝓞 E))
    (I := w.asIdeal) Ideal.le_comap_map).toAlgebra
  refine normalizedFiniteGroupOrder_quadraticResidue k hcard _ ?_ hτ H
  intro a
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  change (extendedPrimeInvolution s hs hF w).bar
    (Ideal.Quotient.mk _ (algebraMap (𝓞 F) (𝓞 E) x)) = _
  rw [extendedPrimeInvolution_mk, hF]
  rfl

variable {K : Type*} [Field K] [NumberField K] [Algebra K F] [Algebra K E]
  [IsScalarTower K F E] (v : HeightOneSpectrum (𝓞 K))

local notation "J" => FinitePlacesAbove F v

include hs hF in
/-- A residue chart compatible with the integer involution yields a product
of special unitary volume factors indexed by places of the fixed field. -/
theorem normalizedFiniteGroupOrder_intermediateResidue
    (hv : ∀ w : J, w.val.asIdeal.ramificationIdx (𝓞 K) = 1)
    {A : Type*} [CommRing A] {c : RingInvolution A}
    (e : (𝓞 E ⧸ v.asIdeal.map (algebraMap (𝓞 K) (𝓞 E))) ≃+* A)
    (he : ∀ x : 𝓞 E, c.bar (e (Ideal.Quotient.mk _ x)) = e (Ideal.Quotient.mk _ (s x)))
    {τ : A} (hτ : IsUnit (τ - c.bar τ)) {n : ℕ} (H : Form c (Fin (n + 1))) :
    normalizedFiniteGroupOrder (specialUnitarySubgroup H) v.asIdeal.absNorm
        (Module.finrank K F * ((n + 1) ^ 2 - 1)) =
      ∏ w : J, specialUnitaryEulerVolume (n + 1) w.val.asIdeal.absNorm
        (quadraticResidueSign (𝓞 E ⧸ extIdeal w.val)) := by
  let d := fun w : J => extendedPrimeInvolution s hs hF w.val
  let g := e.symm.trans (intermediateResidueEquiv v E hv)
  have hg (a : A) : g (c.bar a) = (productInvolution d).bar (g a) := by
    obtain ⟨z, rfl⟩ := e.surjective a
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [he]
    simp only [g, RingEquiv.trans_apply, RingEquiv.symm_apply_apply]
    rfl
  let f := fun w : J => w.val.asIdeal.inertiaDeg (𝓞 K)
  have hf : (∑ w : J, f w) = Module.finrank K F := by
    simpa only [hv, one_mul] using finitePlacesAbove_sum_ramification_inertia (L := F) v
  rw [← hf, normalizedFiniteGroupOrder_hermitianProduct H g hg]
  refine Finset.prod_congr rfl fun w _ => ?_
  have hw : w.val.asIdeal.LiesOver v.asIdeal := w.property
  have hq : v.asIdeal.absNorm ^ f w = w.val.asIdeal.absNorm :=
    Ideal.absNorm_pow_inertiaDeg v.asIdeal w.val.asIdeal
  rw [hq]
  have hu := hτ.map g
  rw [map_sub, hg] at hu
  exact normalizedFiniteGroupOrder_extendedPrime s hs hF w.val
    (τ := g τ w) (hu.map (Pi.evalRingHom _ w)) _

end Langlands.Global
