import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Localization along a regular conductor element -/

universe u v

noncomputable section

namespace Langlands.AlgebraicGeometry

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B]
  (f : A →+* B) (hf : Function.Injective f) (c : A)
  (hcond : ∀ b : B, ∃ a : A, f a = f c * b)

include hf hcond in
/-- An injective extension with a regular conductor element preserves non-zero-divisors. -/
theorem nonZeroDivisors_le_comap_of_regularConductor (hc : f c ∈ nonZeroDivisors B) :
    nonZeroDivisors A ≤ (nonZeroDivisors B).comap f := by
  intro a ha
  have hz (b : B) (hb : f a * b = 0) : b = 0 := by
    obtain ⟨x, hx⟩ := hcond b
    have hx' : f (a * x) = 0 := by
      rw [map_mul, hx, mul_left_comm, hb, mul_zero]
    have hx0 : x = 0 := (mem_nonZeroDivisors_iff_left.mp ha) x (hf (hx'.trans f.map_zero.symm))
    exact (mem_nonZeroDivisors_iff_left.mp hc) b (by rw [← hx, hx0, map_zero])
  exact mem_nonZeroDivisors_iff_left.mpr hz

/-- A regular conductor element identifies the total quotient rings. The proof multiplies
both the numerator and denominator of a fraction by the conductor element. -/
def fractionRingEquivOfRegularConductor (hc : f c ∈ nonZeroDivisors B) :
    FractionRing A ≃+* FractionRing B := by
  let h := nonZeroDivisors_le_comap_of_regularConductor f hf c hcond hc
  let F : FractionRing A →+* FractionRing B := IsLocalization.map (FractionRing B) f h
  apply RingEquiv.ofBijective F
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors A) z
    change IsLocalization.map (FractionRing B) f h (IsLocalization.mk' (FractionRing A) a s) = 0 at hz
    rw [IsLocalization.map_mk', IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨t, ht⟩ := hz
    have ha : a = 0 :=
      hf (((mem_nonZeroDivisors_iff_left.mp t.property) _ ht).trans f.map_zero.symm)
    rw [ha, IsLocalization.mk'_zero]
  · intro z
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (nonZeroDivisors B) z
    obtain ⟨b', hb'⟩ := hcond b
    obtain ⟨s', hs'⟩ := hcond s
    have hs : s' ∈ nonZeroDivisors A := mem_nonZeroDivisors_of_injective hf
      (by rw [hs']; exact (nonZeroDivisors B).mul_mem hc s.prop)
    refine ⟨IsLocalization.mk' (FractionRing A) b' ⟨s', hs⟩, ?_⟩
    change IsLocalization.map (FractionRing B) f h _ = _
    rw [IsLocalization.map_mk', IsLocalization.mk'_eq_iff_eq']
    apply congrArg (algebraMap B (FractionRing B))
    change f b' * (s : B) = b * f s'
    rw [hb', hs']
    ac_rfl

@[simp]
theorem fractionRingEquivOfRegularConductor_algebraMap
    (hc : f c ∈ nonZeroDivisors B) (a : A) :
    fractionRingEquivOfRegularConductor f hf c hcond hc (algebraMap A (FractionRing A) a) =
      algebraMap B (FractionRing B) (f a) := by
  change IsLocalization.map (FractionRing B) f
    (nonZeroDivisors_le_comap_of_regularConductor f hf c hcond hc)
    (algebraMap A (FractionRing A) a) = _
  exact IsLocalization.map_eq _ _

/-- An integrally closed finite algebra with a regular conductor element is the integral
closure in the total quotient ring of the original ring. -/
def integralClosureEquivOfRegularConductor [Algebra A B] [Module.Finite A B] [IsIntegrallyClosed B]
    (hf : Function.Injective (algebraMap A B)) (c : A)
    (hcond : ∀ b : B, ∃ a : A, algebraMap A B a = algebraMap A B c * b)
    (hc : algebraMap A B c ∈ nonZeroDivisors B) :
    B ≃ₐ[A] integralClosure A (FractionRing A) := by
  let e : FractionRing A ≃ₐ[A] FractionRing B :=
    { fractionRingEquivOfRegularConductor (algebraMap A B) hf c hcond hc with
      commutes' := fun a ↦ fractionRingEquivOfRegularConductor_algebraMap (algebraMap A B) hf c hcond hc a }
  let g := IsScalarTower.toAlgHom A B (FractionRing B)
  let i : B →ₐ[A] integralClosure A (FractionRing B) := g.codRestrict _
    fun b ↦ (Algebra.IsIntegral.isIntegral (R := A) b).map g
  have hi : Function.Bijective i := by
    constructor
    · intro a b h
      exact IsFractionRing.injective B (FractionRing B) (congrArg Subtype.val h)
    · intro z
      have hz : IsIntegral B z.val := z.property.tower_top
      obtain ⟨b, hb⟩ := (isIntegrallyClosed_iff (FractionRing B)).mp
        (inferInstance : IsIntegrallyClosed B) hz
      exact ⟨b, Subtype.ext hb⟩
  exact (AlgEquiv.ofBijective i hi).trans (e.symm.mapIntegralClosure)

section BaseEquiv

variable {k C D : Type*} [CommRing k] [CommRing C] [CommRing D]
  [Algebra k A] [Algebra k B] [Algebra k C] [Algebra k D]
  [Algebra A B] [Algebra C D] [IsScalarTower k A B] [IsScalarTower k C D]

private theorem isIntegral_ringEquivOfRingEquiv {z : FractionRing A} (e : A ≃+* C)
    (hz : IsIntegral A z) :
    IsIntegral C (IsFractionRing.ringEquivOfRingEquiv (L := FractionRing C) e z) :=
  hz.map_of_comp_eq e.toRingHom (IsFractionRing.ringEquivOfRingEquiv
    (K := FractionRing A) (L := FractionRing C) e).toRingHom
    (RingHom.ext fun a ↦ (IsFractionRing.ringEquivOfRingEquiv_algebraMap e a).symm)

/-- An algebra equivalence of base rings transports their integral closures in their
total quotient rings. -/
def integralClosureFractionRingCongr (e : A ≃ₐ[k] C) :
    integralClosure A (FractionRing A) ≃ₐ[k] integralClosure C (FractionRing C) := by
  let t : FractionRing A ≃+* FractionRing C := IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv
  refine
    { toFun := fun z ↦ ⟨t z.val, isIntegral_ringEquivOfRingEquiv e.toRingEquiv z.property⟩
      invFun := fun z ↦ ⟨t.symm z.val, by
        rw [show t.symm = IsFractionRing.ringEquivOfRingEquiv e.symm.toRingEquiv by simp [t]]
        exact isIntegral_ringEquivOfRingEquiv e.symm.toRingEquiv z.property⟩
      left_inv := fun z ↦ Subtype.ext (t.symm_apply_apply z.val)
      right_inv := fun z ↦ Subtype.ext (t.apply_symm_apply z.val)
      map_add' := fun x y ↦ Subtype.ext (t.map_add x.val y.val)
      map_mul' := fun x y ↦ Subtype.ext (t.map_mul x.val y.val)
      commutes' := fun a ↦ Subtype.ext ?_ }
  change t (algebraMap k (FractionRing A) a) = algebraMap k (FractionRing C) a
  rw [IsScalarTower.algebraMap_apply k A (FractionRing A),
    IsScalarTower.algebraMap_apply k C (FractionRing C)]
  rw [show t = IsFractionRing.ringEquivOfRingEquiv e.toRingEquiv from rfl,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  exact congrArg (algebraMap C (FractionRing C)) (e.commutes a)

/-- Finite integrally closed algebras with regular conductor elements correspond under an
isomorphism of their base rings. The correspondence extends the base isomorphism. -/
theorem exists_algEquiv_of_regularConductors
    [Module.Finite A B] [Module.Finite C D] [IsIntegrallyClosed B] [IsIntegrallyClosed D]
    (e : A ≃ₐ[k] C)
    (hAB : Function.Injective (algebraMap A B)) (a : A)
    (ha : ∀ b : B, ∃ x : A, algebraMap A B x = algebraMap A B a * b)
    (ha' : algebraMap A B a ∈ nonZeroDivisors B)
    (hCD : Function.Injective (algebraMap C D)) (c : C)
    (hc : ∀ b : D, ∃ x : C, algebraMap C D x = algebraMap C D c * b)
    (hc' : algebraMap C D c ∈ nonZeroDivisors D) :
    ∃ E : B ≃ₐ[k] D, ∀ x : A, E (algebraMap A B x) = algebraMap C D (e x) := by
  let eB := integralClosureEquivOfRegularConductor hAB a ha ha'
  let eD := integralClosureEquivOfRegularConductor hCD c hc hc'
  let E := integralClosureFractionRingCongr e
  refine ⟨(eB.restrictScalars k).trans (E.trans (eD.symm.restrictScalars k)), ?_⟩
  intro x
  change eD.symm (E (eB (algebraMap A B x))) = algebraMap C D (e x)
  rw [eB.commutes]
  apply eD.injective
  rw [AlgEquiv.apply_symm_apply, eD.commutes]
  exact Subtype.ext (IsFractionRing.ringEquivOfRingEquiv_algebraMap e.toRingEquiv x)

end BaseEquiv

end Langlands.AlgebraicGeometry
