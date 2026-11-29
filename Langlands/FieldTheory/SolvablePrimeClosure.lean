import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SeparableClosure
import Mathlib.GroupTheory.Coset.Card

/-! # The compositum of finite solvable extensions with specified prime divisors -/

noncomputable section

open IntermediateField Polynomial

namespace Langlands.FieldTheory

universe u v

variable {k : Type u} {Ω : Type v} [Field k] [Field Ω] [Algebra k Ω]

/-- The finite Galois stages used to form the solvable closure with prime divisors in `P`. -/
def IsSolvablePrimeStage (P : ℕ → Prop) (E : IntermediateField k Ω) : Prop :=
  FiniteDimensional k E ∧ IsGalois k E ∧ Group.IsSolvable (E ≃ₐ[k] E) ∧
    ∀ q : ℕ, q.Prime → q ∣ Module.finrank k E → P q

namespace IsSolvablePrimeStage

variable {P : ℕ → Prop} {E F : IntermediateField k Ω}

theorem bot : IsSolvablePrimeStage P (⊥ : IntermediateField k Ω) := by
  have hcard : Nat.card ((⊥ : IntermediateField k Ω) ≃ₐ[k] (⊥ : IntermediateField k Ω)) = 1 := by
    rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_bot]
  have := (Nat.card_eq_one_iff_unique.mp hcard).1
  refine ⟨inferInstance, inferInstance, inferInstance, fun q hq hdiv => ?_⟩
  rw [IntermediateField.finrank_bot] at hdiv
  exact False.elim (hq.ne_one (Nat.dvd_one.mp hdiv))

theorem sup (hE : IsSolvablePrimeStage P E) (hF : IsSolvablePrimeStage P F) :
    IsSolvablePrimeStage P (E ⊔ F) := by
  rcases hE with ⟨hEfin, hEgal, hEsolv, hEprime⟩
  rcases hF with ⟨hFfin, hFgal, hFsolv, hFprime⟩
  have hgal : IsGalois k (E ⊔ F : IntermediateField k Ω) := {
    to_isSeparable := inferInstance
    to_normal := inferInstance }
  let f := IntermediateField.restrictNormalHomSupProd E F
  have hf : Function.Injective f := IntermediateField.restrictNormalHomSupProd_injective E F
  have hdegree : Module.finrank k (E ⊔ F : IntermediateField k Ω) ∣
      Module.finrank k E * Module.finrank k F := by
    simpa only [Nat.card_prod, IsGalois.card_aut_eq_finrank] using
      Subgroup.card_dvd_of_injective f hf
  refine ⟨inferInstance, hgal, Group.isSolvable_of_isSolvable_injective hf, fun q hq hdiv => ?_⟩
  exact (hq.dvd_mul.mp (hdiv.trans hdegree)).elim (hEprime q hq) (hFprime q hq)

end IsSolvablePrimeStage

/-- The compositum of all stages inside the specified ambient field. -/
def solvablePrimeClosure (P : ℕ → Prop) : IntermediateField k Ω :=
  sSup {E | IsSolvablePrimeStage P E}

variable {P : ℕ → Prop}

theorem le_solvablePrimeClosure {E : IntermediateField k Ω} (hE : IsSolvablePrimeStage P E) :
    E ≤ solvablePrimeClosure P :=
  le_sSup hE

/-- A finite set of elements of the compositum is already in one finite stage. -/
theorem exists_solvablePrimeStage_of_finite {S : Set Ω} (hS : S.Finite)
    (hle : S ⊆ (solvablePrimeClosure P : IntermediateField k Ω)) :
    ∃ E : IntermediateField k Ω, IsSolvablePrimeStage P E ∧ S ⊆ E := by
  have hcompact := IntermediateField.adjoin_finite_isCompactElement (F := k) hS
  obtain ⟨E, hE, hleE⟩ :=
    (isCompactElement_iff_le_of_directed_sSup_le _).mp hcompact
      {E : IntermediateField k Ω | IsSolvablePrimeStage P E} ⟨⊥, IsSolvablePrimeStage.bot⟩
      (fun E hE F hF => ⟨E ⊔ F, IsSolvablePrimeStage.sup hE hF, le_sup_left, le_sup_right⟩)
      (IntermediateField.adjoin_le_iff.mpr hle)
  exact ⟨E, hE, IntermediateField.adjoin_le_iff.mp hleE⟩

instance isGalois_solvablePrimeClosure : IsGalois k (solvablePrimeClosure P : IntermediateField k Ω) := by
  rw [solvablePrimeClosure, sSup_eq_iSup']
  have hNormal (i : {E : IntermediateField k Ω // IsSolvablePrimeStage P E}) : Normal k i.1 :=
    i.2.2.1.to_normal
  have hSep (i : {E : IntermediateField k Ω // IsSolvablePrimeStage P E}) :
      Algebra.IsSeparable k i.1 := i.2.2.1.to_isSeparable
  exact {
    to_isSeparable := IntermediateField.isSeparable_iSup (h := hSep)
    to_normal := IntermediateField.normal_iSup (h := hNormal) }

/-- The coefficients of a polynomial over the compositum all descend to one finite stage. -/
theorem exists_solvablePrimeStage_polynomial (p : (solvablePrimeClosure P : IntermediateField k Ω)[X]) :
    ∃ (E : IntermediateField k Ω) (hE : IsSolvablePrimeStage P E) (q : E[X]),
      q.map (IntermediateField.inclusion (le_solvablePrimeClosure hE)).toRingHom = p := by
  classical
  let S := (Subtype.val : ↥(solvablePrimeClosure P : IntermediateField k Ω) → Ω) ''
    (p.coeffs : Set (solvablePrimeClosure P : IntermediateField k Ω))
  obtain ⟨E, hE, hSE⟩ := exists_solvablePrimeStage_of_finite (P := P) (S := S)
    ((p.coeffs.finite_toSet).image _) (by rintro _ ⟨x, _, rfl⟩; exact x.2)
  let i := IntermediateField.inclusion (le_solvablePrimeClosure hE)
  have hp : p ∈ lifts i.toRingHom := (lifts_iff_coeffs_subset_range p).mpr (by
    intro x hx
    exact ⟨⟨x, hSE ⟨x, hx, rfl⟩⟩, Subtype.ext rfl⟩)
  obtain ⟨q, hq⟩ := (mem_lifts p).mp hp
  exact ⟨E, hE, q, hq⟩

/-- An algebraic element of prime degree outside `P` retains that degree over the compositum. -/
theorem solvablePrimeClosure_minpoly_natDegree {x : Ω} {l : ℕ}
    (hl : l.Prime) (hP : ¬P l) (hdegree : (minpoly k x).natDegree = l) :
    (minpoly (solvablePrimeClosure P : IntermediateField k Ω) x).natDegree = l := by
  let C : IntermediateField k Ω := solvablePrimeClosure P
  have hx : IsIntegral k x := minpoly.ne_zero_iff.mp (by
    intro hz
    rw [hz, natDegree_zero] at hdegree
    exact hl.ne_zero hdegree.symm)
  have hxc : IsIntegral C x := hx.tower_top
  obtain ⟨E, hE, q, hq⟩ := exists_solvablePrimeStage_polynomial (P := P) (minpoly C x)
  have hq0 : q ≠ 0 := by
    intro hz
    rw [hz, Polynomial.map_zero] at hq
    exact minpoly.ne_zero hxc hq.symm
  have hqroot : aeval x q = 0 := by
    let i : Algebra E C := (IntermediateField.inclusion (le_solvablePrimeClosure hE)).toAlgebra
    have : IsScalarTower E C Ω := IsScalarTower.of_algebraMap_eq' rfl
    rw [← aeval_map_algebraMap C, show q.map (algebraMap E C) = minpoly C x from hq,
      minpoly.aeval]
  have hxe : IsIntegral E x := hx.tower_top
  have hle : k⟮x⟯ ≤ (E⟮x⟯).restrictScalars k :=
    IntermediateField.adjoin_simple_le_iff.mpr (IntermediateField.mem_adjoin_simple_self E x)
  have hdiv := IntermediateField.finrank_dvd_of_le_right hle
  change Module.finrank k k⟮x⟯ ∣ Module.finrank k E⟮x⟯ at hdiv
  rw [IntermediateField.adjoin.finrank hx, hdegree,
    ← Module.finrank_mul_finrank k E E⟮x⟯, IntermediateField.adjoin.finrank hxe] at hdiv
  have hgood : l ∣ (minpoly E x).natDegree :=
    (hl.dvd_mul.mp hdiv).resolve_left (fun he => hP (hE.2.2.2 l hl he))
  refine le_antisymm ?_ ?_
  · calc
      (minpoly C x).natDegree ≤ ((minpoly k x).map (algebraMap k C)).natDegree :=
        natDegree_le_of_dvd (minpoly.dvd_map_of_isScalarTower k C x)
          (Polynomial.map_ne_zero (minpoly.ne_zero hx))
      _ = l := by simpa using hdegree
  · calc
      l ≤ (minpoly E x).natDegree := Nat.le_of_dvd (minpoly.natDegree_pos hxe) hgood
      _ ≤ q.natDegree := natDegree_le_of_dvd (minpoly.dvd E x hqroot) hq0
      _ = (minpoly C x).natDegree := by rw [← hq, natDegree_map]

/-- Adjoining a separable extension of prime degree outside `P` to the compositum preserves
its degree. -/
def SolvablePrimeClosureDegreeStatement : Prop :=
  ∀ (k : Type u) (Ω : Type v) [Field k] [Field Ω] [Algebra k Ω]
    (P : ℕ → Prop) (L : IntermediateField k Ω) [FiniteDimensional k L]
    [Algebra.IsSeparable k L], (Module.finrank k L).Prime → ¬P (Module.finrank k L) →
    let C : IntermediateField k Ω := solvablePrimeClosure P
    Module.finrank C (IntermediateField.adjoin C (L : Set Ω)) = Module.finrank k L

theorem solvablePrimeClosureDegree : SolvablePrimeClosureDegreeStatement.{u, v} := by
  intro k Ω _ _ _ P L _ _ hp hP C
  obtain ⟨x, hx⟩ := Field.exists_primitive_element k L
  have hgen : k⟮(x : Ω)⟯ = L := by
    simpa only [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top] using
      congrArg IntermediateField.lift hx
  have hxk : IsIntegral k (x : Ω) := (IsIntegral.of_finite k x).map L.val
  have hdegree : (minpoly k (x : Ω)).natDegree = Module.finrank k L := by
    rw [← IntermediateField.adjoin.finrank hxk, hgen]
  have hgenC : C⟮(x : Ω)⟯ = IntermediateField.adjoin C (L : Set Ω) := by
    apply IntermediateField.restrictScalars_injective k
    rw [IntermediateField.restrictScalars_adjoin_eq_sup,
      IntermediateField.restrictScalars_adjoin_eq_sup, hgen, IntermediateField.adjoin_self]
  rw [← hgenC, IntermediateField.adjoin.finrank hxk.tower_top]
  exact solvablePrimeClosure_minpoly_natDegree hp hP hdegree

end Langlands.FieldTheory
