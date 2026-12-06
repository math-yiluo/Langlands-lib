import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finsupp.Fintype
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.Tactic.Linarith

/-! # Finite generation for the raising operators of the rank-one quadric -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean.RankOneQuadric

open MvPolynomial

variable {J : Type*} [Fintype J] [DecidableEq J]

local notation "A" => J ⊕ J
local notation "P" => MvPolynomial A ℂ

private def side (i : A) : Bool := Sum.elim (fun _ => false) (fun _ => true) i

private def opposite (i : A) : A := i.swap

private def sideDegree (i : A) (d : A →₀ ℕ) : ℕ :=
  ∑ j ∈ Finset.univ.filter (fun j => side j = side i), d j

/-- The Euler derivation for the family of coordinates containing `i`. -/
def sideEuler (i : A) : Derivation ℂ P P :=
  ∑ j ∈ Finset.univ.filter (fun j => side j = side i), (X j : P) • pderiv j

/-- The operator differentiates in the opposite coordinate and raises the
degree in the family of `i` with coefficient given by the parameter
minus its Euler degree. -/
def raising (parameter : Bool → ℂ) (i : A) : Module.End ℂ P :=
  (pderiv (opposite i)).toLinearMap +
    (LinearMap.mulLeft ℂ (X i)).comp
      (parameter (side i) • LinearMap.id - (sideEuler i).toLinearMap)

omit [DecidableEq J] in
private theorem sideEuler_monomial (i : A) (d : A →₀ ℕ) (c : ℂ) :
    sideEuler i (monomial d c) = (sideDegree i d : ℂ) • monomial d c := by
  let ev : Derivation ℂ P P →+ P :=
    { toFun := fun D => D (monomial d c), map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (sideEuler i) = _
  rw [sideEuler, map_sum]
  change ∑ j ∈ Finset.univ.filter (fun j => side j = side i),
    (X j : P) * pderiv j (monomial d c) = _
  simp only [sideDegree, X_mul_pderiv_monomial, Nat.cast_sum]
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => (Nat.cast_smul_eq_nsmul ℂ (d j) _).symm

omit [DecidableEq J] in
private theorem raising_monomial (parameter : Bool → ℂ) (i : A) (d : A →₀ ℕ) :
    raising parameter i (monomial d 1) =
      (d (opposite i) : ℂ) • monomial (d - Finsupp.single (opposite i) 1) 1 +
      (parameter (side i) - (sideDegree i d : ℂ)) • monomial (d + Finsupp.single i 1) 1 := by
  change pderiv (opposite i) (monomial d 1) +
    X i * (parameter (side i) • monomial d 1 - sideEuler i (monomial d 1)) = _
  rw [sideEuler_monomial, ← sub_smul, mul_smul_comm]
  have hx : X i * monomial d (1 : ℂ) = monomial (d + Finsupp.single i 1) 1 := by
    rw [X, monomial_mul_monomial, one_mul, add_comm]
  rw [hx, pderiv_monomial]
  simp only [one_mul, smul_monomial, smul_eq_mul, mul_one]

private def totalExponent (d : A →₀ ℕ) : ℕ := ∑ i, d i

omit [DecidableEq J] in
private theorem totalExponent_add (d e : A →₀ ℕ) :
    totalExponent (d + e) = totalExponent d + totalExponent e := by
  simp [totalExponent, Finset.sum_add_distrib]

private theorem totalExponent_single (i : A) :
    totalExponent (Finsupp.single i 1) = 1 := by
  simp [totalExponent, Finsupp.single_apply]

private theorem totalExponent_tsub_lt (d : A →₀ ℕ) (i : A) (hi : d i ≠ 0) :
    totalExponent (d - Finsupp.single i 1) < totalExponent d := by
  have h := totalExponent_add (d - Finsupp.single i 1) (Finsupp.single i 1)
  rw [Finsupp.sub_add_single_one_cancel hi, totalExponent_single] at h
  omega

omit [DecidableEq J] in
private theorem totalExponent_tsub_le (d : A →₀ ℕ) (i : A) :
    totalExponent (d - Finsupp.single i 1) ≤ totalExponent d := by
  apply Finset.sum_le_sum
  intro j _
  exact Nat.sub_le _ _

private def box (B : ℕ) : Finset P := by
  classical
  exact Finset.univ.image fun f : A → Fin B =>
    monomial ((Finsupp.equivFunOnFinite (α := A) (M := ℕ)).symm fun i => (f i).val) 1

private theorem monomial_mem_box (B : ℕ) (d : A →₀ ℕ) (hd : ∀ i, d i < B) :
    monomial d 1 ∈ box B := by
  classical
  refine Finset.mem_image.mpr ⟨fun i => ⟨d i, hd i⟩, Finset.mem_univ _, ?_⟩
  rw [Finsupp.equivFunOnFinite_symm_coe d]

/-- For each parameter a finite set of monomials generates the polynomial
space under the raising operators. This statement also applies to their
images under a surjective linear map that intertwines the operators. -/
theorem exists_finite_raising_generators (parameter : Bool → ℂ) :
    ∃ B : Finset P, ∀ S : Submodule ℂ P,
      (∀ p ∈ B, p ∈ S) → (∀ i : A, ∀ p ∈ S, raising parameter i p ∈ S) → S = ⊤ := by
  classical
  obtain ⟨B, hB⟩ := exists_nat_gt (max 0 (max (parameter false).re (parameter true).re + 1))
  have hBpos : 0 < B := by exact_mod_cast (le_max_left _ _).trans_lt hB
  have hBparam := (le_max_right _ _).trans_lt hB
  have hParam (i : A) : (parameter (side i)).re + 1 < (B : ℝ) := by
    cases side i
    · exact (add_le_add (le_max_left _ _) le_rfl).trans_lt hBparam
    · exact (add_le_add (le_max_right _ _) le_rfl).trans_lt hBparam
  refine ⟨box B, fun S hbox hstab => ?_⟩
  have hm (n : ℕ) (d : A →₀ ℕ) (hdn : totalExponent d = n) : monomial d 1 ∈ S := by
    induction n using Nat.strong_induction_on generalizing d with
    | h n ih =>
      by_cases hsmall : ∀ i, d i < B
      · exact hbox _ (monomial_mem_box B d hsmall)
      push Not at hsmall
      obtain ⟨i, hi⟩ := hsmall
      have hdi : d i ≠ 0 := by omega
      let e := d - Finsupp.single i 1
      have he : totalExponent e < n := (totalExponent_tsub_lt d i hdi).trans_eq hdn
      have he' : totalExponent (e - Finsupp.single (opposite i) 1) < n :=
        (totalExponent_tsub_le e (opposite i)).trans_lt he
      have hcoef : parameter (side i) - (sideDegree i e : ℂ) ≠ 0 := by
        intro hz
        have hdeg : e i ≤ sideDegree i e :=
          Finset.single_le_sum (f := fun j => e j) (fun j _ => Nat.zero_le _)
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
        have hi' : e i = d i - 1 := by simp [e, Finsupp.tsub_apply]
        rw [hi'] at hdeg
        have hr : (parameter (side i)).re = (sideDegree i e : ℝ) := by
          simpa using congrArg Complex.re (sub_eq_zero.mp hz)
        have hN : B ≤ sideDegree i e + 1 := by omega
        have hR : (B : ℝ) ≤ (sideDegree i e : ℝ) + 1 := by exact_mod_cast hN
        have h := hParam i
        linarith
      have hs := hstab i _ (ih _ he _ rfl)
      rw [raising_monomial, Finsupp.sub_add_single_one_cancel hdi] at hs
      have hterm := S.smul_mem (e (opposite i) : ℂ) (ih _ he' _ rfl)
      exact (S.smul_mem_iff hcoef).mp ((S.add_mem_iff_right hterm).mp hs)
  apply top_unique
  intro p hp
  clear hp
  induction p using MvPolynomial.induction_on' with
  | monomial d c =>
    simpa only [smul_monomial, smul_eq_mul, mul_one] using S.smul_mem c (hm _ d rfl)
  | add p q hp hq => exact S.add_mem hp hq

/-- The normalized incidence relation of the vector and covector coordinates. -/
def quadric : P := (∑ i : J, X (Sum.inl i) * X (Sum.inr i)) - 1

private theorem pderiv_quadric (i : A) : pderiv i (quadric : P) = X (opposite i) := by
  classical
  rw [quadric, map_sub, map_sum, pderiv_one, sub_zero]
  cases i with
  | inl i => simp [pderiv_X, opposite, smul_eq_mul, Pi.single_apply, mul_ite, eq_comm]
  | inr i => simp [pderiv_X, opposite, smul_eq_mul, Pi.single_apply, mul_ite, eq_comm]

private theorem sideEuler_quadric (i : A) : sideEuler i (quadric : P) = quadric + 1 := by
  classical
  let ev : Derivation ℂ P P →+ P :=
    { toFun := fun D => D (quadric : P), map_zero' := rfl, map_add' := fun _ _ => rfl }
  change ev (sideEuler i) = _
  rw [sideEuler, map_sum]
  change ∑ j ∈ Finset.univ.filter (fun j => side j = side i), X j * pderiv j (quadric : P) = _
  simp only [pderiv_quadric]
  rw [quadric, sub_add_cancel]
  simp only [Finset.sum_filter, Fintype.sum_sum_type]
  cases i with
  | inl i => simp [side, opposite]
  | inr i => simp [side, opposite, mul_comm]

private theorem raising_quadric_mul (parameter : Bool → ℂ) (i : A) (p : P) :
    raising parameter i (quadric * p) = quadric * (raising parameter i p - X i * p) := by
  change pderiv (opposite i) (quadric * p) + X i *
      (parameter (side i) • (quadric * p) - sideEuler i (quadric * p)) =
    quadric * (pderiv (opposite i) p + X i *
      (parameter (side i) • p - sideEuler i p) - X i * p)
  have hop : opposite (opposite i) = i := by cases i <;> rfl
  rw [Derivation.leibniz, Derivation.leibniz, pderiv_quadric, hop, sideEuler_quadric]
  simp only [Algebra.smul_def, Algebra.algebraMap_self_apply]
  ring

private def quadricRelation : Submodule ℂ P := (Ideal.span ({quadric} : Set P)).restrictScalars ℂ

local notation "Q" => quadricRelation (J := J)

/-- The coordinate space of the rank-one quadric. -/
abbrev QuadricPolynomials := P ⧸ Q

/-- The raising action descends through the incidence relation. -/
def quadricRaising (parameter : Bool → ℂ) (i : A) :
    Module.End ℂ (QuadricPolynomials (J := J)) :=
  (Q).liftQ ((Q).mkQ.comp (raising parameter i)) (by
    intro p hp
    change p ∈ Ideal.span ({quadric} : Set P) at hp
    obtain ⟨w, rfl⟩ := Ideal.mem_span_singleton.mp hp
    apply (Submodule.Quotient.mk_eq_zero Q).mpr
    change raising parameter i (quadric * w) ∈ Ideal.span ({quadric} : Set P)
    rw [raising_quadric_mul]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _))

@[simp] theorem quadricRaising_mkQ (parameter : Bool → ℂ) (i : A) (p : P) :
    quadricRaising parameter i ((Q).mkQ p) = (Q).mkQ (raising parameter i p) :=
  rfl

/-- A finite family of monomial classes generates the quadric polynomial
space under the descended raising actions. -/
theorem exists_finite_quadricRaising_generators (parameter : Bool → ℂ) :
    ∃ B : Finset (QuadricPolynomials (J := J)), ∀ S : Submodule ℂ (QuadricPolynomials (J := J)),
      (∀ p ∈ B, p ∈ S) → (∀ i : A, ∀ p ∈ S, quadricRaising parameter i p ∈ S) → S = ⊤ := by
  classical
  obtain ⟨B, hB⟩ := exists_finite_raising_generators (J := J) parameter
  refine ⟨B.image (Q).mkQ, fun S hbox hstab => ?_⟩
  have htop : S.comap (Q).mkQ = ⊤ := hB _ (fun p hp => hbox _ (Finset.mem_image_of_mem _ hp))
    (fun i p hp => by
      change (Q).mkQ (raising parameter i p) ∈ S
      rw [← quadricRaising_mkQ]
      exact hstab i _ hp)
  apply top_unique
  intro q _
  obtain ⟨p, rfl⟩ := (Q).mkQ_surjective q
  exact (eq_top_iff.mp htop) Submodule.mem_top

end Langlands.Archimedean.RankOneQuadric
