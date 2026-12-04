import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Localization.Finiteness
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-! # A monic model of a finite extension over the generic open -/

noncomputable section

open Function Algebra Polynomial
open scoped nonZeroDivisors

namespace Langlands.AlgebraicGeometry.PointTopology

variable {A B : Type*} [CommRing A] [IsDomain A] [CharZero A] [CommRing B] [IsDomain B]
variable [Algebra A B] [FaithfulSMul A B] [Module.Finite A B]

/-- In a finite extension of characteristic-zero domains, one integral element
generates the extension algebra after inverting a nonzero base element.
The multiplier can be chosen uniformly for the original finite module. -/
theorem exists_generator_and_multiplier :
    ∃ (b : B) (d : A), d ≠ 0 ∧
      ∀ x : B, d • x ∈ Algebra.adjoin A ({b} : Set B) := by
  let K := FractionRing A
  let L := FractionRing B
  have : IsScalarTower A B L := inferInstance
  let : Algebra K L := FractionRing.liftAlgebra A L
  have : IsScalarTower A K L := FractionRing.isScalarTower_liftAlgebra A L
  have : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective A K)
  have : FiniteDimensional K L := Module.Finite.of_isLocalization A B A⁰
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  obtain ⟨⟨b, c⟩, h⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid B A⁰) α
  obtain ⟨a, ha, hac⟩ := Submonoid.mem_map.mp c.property
  have he : α * algebraMap K L (algebraMap A K a) = algebraMap B L b := by
    rw [← IsScalarTower.algebraMap_apply A K L, IsScalarTower.algebraMap_apply A B L, hac]
    exact h
  have hb : IntermediateField.adjoin K ({algebraMap B L b} : Set L) = ⊤ := by
    rw [← he, IntermediateField.adjoin_simple_mul_algebraMap _ _
      (fun h => nonZeroDivisors.ne_zero ha ((IsFractionRing.injective A K) (h.trans (map_zero _).symm)))]
    exact hα
  let T := Algebra.adjoin A ({b} : Set B)
  let β := algebraMap B L b
  have hK : Algebra.adjoin K ({β} : Set L) = ⊤ :=
    Algebra.adjoin_eq_top_of_primitive_element (Algebra.IsAlgebraic.isAlgebraic β) hb
  let f : B →ₐ[A] L := IsScalarTower.toAlgHom A B L
  have hT : T.map f = Algebra.adjoin A ({β} : Set L) := by
    show (Algebra.adjoin A ({b} : Set B)).map f = _
    rw [AlgHom.map_adjoin, Set.image_singleton]
    rfl
  have hex (x : B) : ∃ t : A⁰, (t : A) • x ∈ T := by
    obtain ⟨t, ht⟩ := multiple_mem_adjoin_of_mem_localization_adjoin A⁰ K ({β} : Set L)
      (f x) (hK.symm ▸ Algebra.mem_top)
    change (t : A) • f x ∈ Algebra.adjoin A ({β} : Set L) at ht
    rw [← hT, ← map_smul] at ht
    obtain ⟨z, hz, heq⟩ := Subalgebra.mem_map.mp ht
    exact ⟨t, (IsFractionRing.injective B L heq) ▸ hz⟩
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A) (M := B)
  choose t ht using fun x : s => hex x.val
  let δ : A⁰ := ∏ x : s, t x
  let S := T.toSubmodule.comap (LinearMap.lsmul A B δ.val)
  have hS : Submodule.span A (s : Set B) ≤ S := by
    apply Submodule.span_le.mpr
    intro x hx
    let i : s := ⟨x, hx⟩
    change (δ : A) • x ∈ T
    obtain ⟨u, hdu⟩ : t i ∣ δ := Finset.dvd_prod_of_mem t (Finset.mem_univ i)
    rw [hdu, Submonoid.coe_mul, mul_comm, mul_smul]
    exact T.toSubmodule.smul_mem u.val (ht i)
  rw [hs] at hS
  exact ⟨b, δ.val, nonZeroDivisors.ne_zero δ.property,
    fun x => hS (Submodule.mem_top : x ∈ (⊤ : Submodule A B))⟩

variable {R : Type*} [CommRing R] [IsDomain R] [CharZero R] [IsIntegrallyClosed R]

omit [IsIntegrallyClosed R] in
private theorem resultant_derivative_map (p : Polynomial R) (hm : p.Monic)
    {K : Type*} [Field K] [CharZero K] (e : R →+* K) :
    (p.map e).resultant (p.map e).derivative = e (p.resultant p.derivative) := by
  have hd : (p.derivative.map e).natDegree = p.derivative.natDegree := by
    rw [← derivative_map, natDegree_derivative, natDegree_derivative, hm.natDegree_map]
  rw [derivative_map]
  change Polynomial.resultant (p.map e) (p.derivative.map e)
    (p.map e).natDegree (p.derivative.map e).natDegree = _
  rw [hm.natDegree_map, hd, Polynomial.resultant_map_map]

/-- An irreducible monic polynomial over an integrally closed characteristic-zero
domain has a nonzero resultant with its derivative, and specializes to a separable
polynomial wherever this resultant stays nonzero. -/
theorem exists_separable_specialization_open (p : Polynomial R) (hm : p.Monic) (hi : Irreducible p) :
    ∃ g : R, g ≠ 0 ∧ ∀ {K : Type*} [Field K] [CharZero K] (e : R →+* K),
      e g ≠ 0 → (p.map e).Separable := by
  let g := p.resultant p.derivative
  let K := FractionRing R
  let : CharZero K := charZero_of_injective_algebraMap (IsFractionRing.injective R K)
  let e := algebraMap R K
  have hsep : (p.map e).Separable := ((hm.irreducible_iff_irreducible_map_fraction_map).mp hi).separable
  refine ⟨g, ?_, ?_⟩
  · intro h
    exact Polynomial.resultant_ne_zero (p.map e) (p.map e).derivative hsep
      ((resultant_derivative_map p hm e).trans
        (by rw [show p.resultant (derivative p) = 0 from h, map_zero]))
  · intro L _ _ φ h
    by_contra hn
    exact h ((resultant_derivative_map p hm φ).symm.trans
      (Polynomial.resultant_eq_zero_iff.mpr ⟨Or.inl (hm.map φ).ne_zero, hn⟩))

end Langlands.AlgebraicGeometry.PointTopology
