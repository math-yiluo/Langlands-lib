import Langlands.Endoscopy.Cover.PinnedDualCentralizer
import Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits
import Langlands.GroupScheme.Rational.OrthogonalOrbitSpecialLinear

/-! # Uniqueness of the dual simple Tits elements of a pinned dual group

A dual simple Tits element `m = x_i(1) u(-1) x_i(1)` of a pinned dual group, built from an
arbitrary (abstract) root homomorphism `u` of the negative simple coroot, is the matrix of the
pinned lift of the simple reflection. The argument is a rank-one computation in the image of the
binary special linear group attached to the simple root, together with the centralizer of the
pinned matrix torus.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Multiplicative Matrix
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.SpecialLinear.BinaryPresentation

universe u v w

namespace Langlands.Endoscopy.Cover

namespace SimpleTitsUnique

/-! ### Identities in `SL₂` -/

section Matrices

variable {E : Type*} [Field E]

theorem coe_upper (t : E) :
    ((upper t : SpecialLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = !![1, t; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]

theorem coe_lower (t : E) :
    ((lower t : SpecialLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) = !![1, 0; t, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.SpecialLinearGroup.transvection_coe]

theorem coe_diag (s : Eˣ) :
    ((diag s : SpecialLinearGroup (Fin 2) E) : Matrix (Fin 2) (Fin 2) E) =
      !![(s : E), 0; 0, (s : E)⁻¹] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Langlands.GroupScheme.SpecialLinear.Root.contractingMatrix]

theorem upper_add' (a c : E) : (upper (a + c) : SpecialLinearGroup (Fin 2) E) = upper a * upper c := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_upper, coe_upper, coe_upper]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem lower_add' (a c : E) : (lower (a + c) : SpecialLinearGroup (Fin 2) E) = lower a * lower c := by
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, coe_lower, coe_lower, coe_lower]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem upper_zero' : (upper 0 : SpecialLinearGroup (Fin 2) E) = 1 := by
  ext i j
  rw [coe_upper, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp

theorem lower_zero' : (lower 0 : SpecialLinearGroup (Fin 2) E) = 1 := by
  ext i j
  rw [coe_lower, Matrix.SpecialLinearGroup.coe_one]
  fin_cases i <;> fin_cases j <;> simp

/-- The two expressions of the standard Weyl element. -/
theorem lower_upper_lower :
    (lower (-1) * upper 1 * lower (-1) : SpecialLinearGroup (Fin 2) E) =
      upper 1 * lower (-1) * upper 1 := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_upper, coe_lower, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp

/-- The standard Weyl element carries the upper unipotent `upper (-c)` to `lower c`. -/
theorem upper_neg_mul_weyl (c : E) :
    (upper (-c) * (upper 1 * lower (-1) * upper 1) : SpecialLinearGroup (Fin 2) E) =
      (upper 1 * lower (-1) * upper 1) * lower c := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_upper, coe_lower, Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp

/-- The big-cell factorization of `upper b * lower c` when `1 + b c ≠ 0`. -/
theorem upper_mul_lower (b c : E) (s : Eˣ) (hs : (s : E) = 1 + b * c) :
    (upper b * lower c : SpecialLinearGroup (Fin 2) E) =
      lower (c / s) * diag s * upper (b / s) := by
  have hs0 : (s : E) ≠ 0 := s.ne_zero
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_upper, coe_lower, coe_diag,
    Matrix.mul_fin_two]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> rw [hs] <;> ring

/-- `w(a) w(-b) = diag(a / b)`, where `w(a) = upper a * lower (-a⁻¹) * upper a`. -/
theorem weyl_mul_weyl (a b : E) (ha : a ≠ 0) (hb : b ≠ 0) :
    (upper a * lower (-a⁻¹) * upper a * (upper (-b) * lower b⁻¹ * upper (-b)) :
        SpecialLinearGroup (Fin 2) E) =
      diag (Units.mk0 (a / b) (div_ne_zero ha hb)) := by
  ext i j
  simp only [Matrix.SpecialLinearGroup.coe_mul, coe_upper, coe_lower, coe_diag,
    Matrix.mul_fin_two, Units.val_mk0]
  fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

end Matrices

/-! ### The rank-one argument in an abstract group -/

section Abstract

variable {G A : Type*} [Group G] [CommGroup A] (J : A →* G)
  (φ : SpecialLinearGroup (Fin 2) ℂ →* G) (χ : A →* ℂˣ)

theorem conj_mul3 (g a b c : G) : g * (a * b * c) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) *
    (g * c * g⁻¹) := by
  group

theorem phi_upper_neg (c : ℂ) : φ (upper (-c)) = (φ (upper c))⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← map_mul, ← upper_add', neg_add_cancel, upper_zero', map_one]

theorem phi_upper_add (a c : ℂ) : φ (upper (a + c)) = φ (upper a) * φ (upper c) := by
  rw [upper_add', map_mul]

theorem phi_lower_add (a c : ℂ) : φ (lower (a + c)) = φ (lower a) * φ (lower c) := by
  rw [lower_add', map_mul]

variable {J φ χ}

section Hyp

variable (hχ : Function.Surjective χ)
  (hup : ∀ t c, J t * φ (upper c) * (J t)⁻¹ = φ (upper ((χ t : ℂ) * c)))
  (hlo : ∀ t c, J t * φ (lower c) * (J t)⁻¹ = φ (lower ((χ t : ℂ)⁻¹ * c)))

include hup hlo in
/-- The diagonal elements of the rank-one image commute with the torus. -/
theorem torus_mul_diag (t : A) (s : ℂˣ) : J t * φ (diag s) = φ (diag s) * J t := by
  have hz : ((χ t : ℂ)) ≠ 0 := (χ t).ne_zero
  have hs : (s : ℂ) ≠ 0 := s.ne_zero
  have h1 : diag s = upper (s : ℂ) * lower (-(s : ℂ)⁻¹) * upper (s : ℂ) *
      (upper (-1) * lower (1 : ℂ)⁻¹ * upper (-1)) := by
    rw [weyl_mul_weyl _ _ hs one_ne_zero]
    congr 1
    ext
    simp
  have h2 : diag s = upper ((χ t : ℂ) * s) * lower (-((χ t : ℂ) * s)⁻¹) *
      upper ((χ t : ℂ) * s) *
      (upper (-(χ t : ℂ)) * lower ((χ t : ℂ))⁻¹ * upper (-(χ t : ℂ))) := by
    rw [weyl_mul_weyl _ _ (mul_ne_zero hz hs) hz]
    congr 1
    ext
    simp only [Units.val_mk0]
    field_simp
  rw [← mul_inv_eq_iff_eq_mul]
  conv_lhs => rw [h1]
  simp only [map_mul]
  rw [show ∀ a b c d e f : G, J t * (a * b * c * (d * e * f)) * (J t)⁻¹ =
      (J t * a * (J t)⁻¹) * (J t * b * (J t)⁻¹) * (J t * c * (J t)⁻¹) *
        ((J t * d * (J t)⁻¹) * (J t * e * (J t)⁻¹) * (J t * f * (J t)⁻¹)) from
      fun a b c d e f => by group]
  simp only [hup, hlo]
  have e1 : (χ t : ℂ)⁻¹ * -(s : ℂ)⁻¹ = -((χ t : ℂ) * s)⁻¹ := by rw [mul_inv]; ring
  have e2 : (χ t : ℂ) * -1 = -(χ t : ℂ) := by ring
  have e3 : (χ t : ℂ)⁻¹ * (1 : ℂ)⁻¹ = (χ t : ℂ)⁻¹ := by rw [inv_one, mul_one]
  rw [e1, e2, e3]
  conv_rhs => rw [h2]
  simp only [map_mul]

include hχ in
/-- There is a torus element acting on the upper root group by any given scalar. -/
theorem exists_chi_eq (z : ℂ) (hz : z ≠ 0) : ∃ t, (χ t : ℂ) = z := by
  obtain ⟨t, ht⟩ := hχ (Units.mk0 z hz)
  exact ⟨t, by rw [ht, Units.val_mk0]⟩

variable (hinj : ∀ c c', φ (upper c) = φ (upper c') → c = c')
  (hinj' : ∀ c c', φ (lower c) = φ (lower c') → c = c')

include hχ hup hlo hinj hinj' in
/-- The upper and lower root groups of the rank-one image meet trivially. -/
theorem lower_eq_zero_of_eq_upper {c d : ℂ} (h : φ (lower c) = φ (upper d)) : c = 0 := by
  obtain ⟨t, ht⟩ := exists_chi_eq hχ 2 two_ne_zero
  have h2 := congrArg (fun g => J t * g * (J t)⁻¹) h
  simp only [hup, hlo, ht] at h2
  have hc : φ (lower c) = φ (lower (2⁻¹ * c)) * φ (lower (2⁻¹ * c)) := by
    rw [← phi_lower_add]
    congr 2
    ring
  have hd : φ (upper (2 * d)) * φ (upper (2 * d)) = φ (upper (4 * d)) := by
    rw [← phi_upper_add]
    congr 2
    ring
  rw [h2, hd, h] at hc
  have hd0 : d = 0 := by
    have := hinj _ _ hc
    linear_combination -this / 3
  rw [hd0, upper_zero', map_one, ← map_one φ, ← lower_zero'] at h
  exact hinj' _ _ h

include hχ hup hlo hinj hinj' in
/-- Uniqueness of the lower factor in `lower a * σ * upper e` with `σ` centralizing the torus,
against a factorization through a torus element. -/
theorem lower_unique {a a' e e' : ℂ} {σ : G} (t' : A) (hσ : ∀ t, J t * σ = σ * J t)
    (h : φ (lower a) * σ * φ (upper e) = φ (lower a') * J t' * φ (upper e')) : a = a' := by
  set c := a - a' with hcdef
  set d := e' - e with hddef
  have hA : φ (lower a) = φ (lower a') * φ (lower c) := by
    rw [← phi_lower_add]
    congr 2
    ring
  have hE : φ (upper e') = φ (upper d) * φ (upper e) := by
    rw [← phi_upper_add]
    congr 2
    ring
  rw [hA, hE] at h
  have h1 : φ (lower c) * σ = J t' * φ (upper d) := by
    simp only [mul_assoc] at h
    have h' := mul_left_cancel h
    rw [← mul_assoc, ← mul_assoc] at h'
    exact mul_right_cancel h'
  obtain ⟨t, ht⟩ := exists_chi_eq hχ 2 two_ne_zero
  have h2 : φ (lower (2⁻¹ * c)) * σ = J t' * φ (upper (2 * d)) := by
    have := congrArg (fun g => J t * g * (J t)⁻¹) h1
    rw [show J t * (φ (lower c) * σ) * (J t)⁻¹ = (J t * φ (lower c) * (J t)⁻¹) *
        (J t * σ * (J t)⁻¹) by group, show J t * (J t' * φ (upper d)) * (J t)⁻¹ =
        (J t * J t' * (J t)⁻¹) * (J t * φ (upper d) * (J t)⁻¹) by group, hup, hlo, ht,
        hσ, mul_inv_cancel_right, ← map_mul, ← map_inv, ← map_mul, mul_comm t t',
        mul_inv_cancel_right] at this
    exact this
  have h3 : φ (lower (2⁻¹ * c - c)) = φ (upper ((χ t' : ℂ) * d)) := by
    rw [sub_eq_add_neg, phi_lower_add, show -c = (-1) * c by ring,
      show φ (lower ((-1) * c)) = (φ (lower c))⁻¹ by
        rw [eq_inv_iff_mul_eq_one, ← phi_lower_add, show (-1) * c + c = 0 by ring,
          lower_zero', map_one],
      ← hup t' d]
    have hσ' : σ = (φ (lower c))⁻¹ * (J t' * φ (upper d)) := by
      rw [← h1]
      group
    rw [hσ'] at h2
    calc φ (lower (2⁻¹ * c)) * (φ (lower c))⁻¹
        = φ (lower (2⁻¹ * c)) * ((φ (lower c))⁻¹ * (J t' * φ (upper d))) *
            (φ (upper d))⁻¹ * (J t')⁻¹ := by group
      _ = J t' * φ (upper (2 * d)) * (φ (upper d))⁻¹ * (J t')⁻¹ := by rw [h2]
      _ = J t' * φ (upper d) * (J t')⁻¹ := by
        rw [show (2 : ℂ) * d = d + d by ring, phi_upper_add]
        group
  have := lower_eq_zero_of_eq_upper hχ hup hlo hinj hinj' h3
  have hc0 : c = 0 := by linear_combination -2 * this
  rw [hcdef] at hc0
  exact sub_eq_zero.mp hc0

include hχ hup hlo hinj hinj' in
/-- **The rank-one uniqueness.** Let `u` be an abstract root homomorphism of the negative root
for the torus `J`. If `x(1) u(-1) x(1)` equals the standard Weyl element times a torus element
`J t₀`, then `J t₀ = 1`. -/
theorem torus_eq_one (U : Multiplicative ℂ →* G)
    (hU : ∀ t c, J t * U c * (J t)⁻¹ = U (ofAdd ((χ t : ℂ)⁻¹ * toAdd c))) (t₀ : A)
    (hm : φ (upper 1 * lower (-1) * upper 1) * J t₀ =
      φ (upper 1) * U (ofAdd (-1)) * φ (upper 1)) :
    J t₀ = 1 := by
  set τ := J t₀ with hτdef
  set ν : ℂ := (χ t₀ : ℂ) with hνdef
  have hν : ν ≠ 0 := (χ t₀).ne_zero
  have hτx : ∀ c, τ * φ (upper c) = φ (upper (ν * c)) * τ := fun c => by
    rw [← hup t₀ c, inv_mul_cancel_right]
  have hτy : ∀ c, τ * φ (lower c) = φ (lower (ν⁻¹ * c)) * τ := fun c => by
    rw [← hlo t₀ c, inv_mul_cancel_right]
  have hxτ : ∀ c, φ (upper c) * τ = τ * φ (upper (ν⁻¹ * c)) := fun c => by
    rw [hτx, ← mul_assoc, mul_inv_cancel₀ hν, one_mul]
  have hcomm : ∀ t, J t * τ * (J t)⁻¹ = τ := fun t => by
    rw [hτdef, ← map_mul, mul_comm, map_mul, mul_inv_cancel_right]
  -- `u(-1) = y(-1) τ x(ν⁻¹ - 1)`
  have hu1 : U (ofAdd (-1)) = φ (lower (-1)) * τ * φ (upper (ν⁻¹ - 1)) := by
    calc U (ofAdd (-1))
        = (φ (upper 1))⁻¹ * (φ (upper 1) * U (ofAdd (-1)) * φ (upper 1)) *
            (φ (upper 1))⁻¹ := by group
      _ = (φ (upper 1))⁻¹ * (φ (upper 1) * φ (lower (-1)) * φ (upper 1) * τ) *
            (φ (upper 1))⁻¹ := by rw [← hm, map_mul, map_mul]
      _ = φ (lower (-1)) * (φ (upper 1) * τ) * (φ (upper 1))⁻¹ := by group
      _ = φ (lower (-1)) * τ * φ (upper (ν⁻¹ - 1)) := by
        rw [hxτ, ← phi_upper_neg, mul_assoc, mul_assoc, ← phi_upper_add, mul_one,
          sub_eq_add_neg, mul_assoc]
  -- `u(-z) = y(-z) τ x(z⁻¹ (ν⁻¹ - 1))`
  have huz : ∀ z : ℂ, z ≠ 0 →
      U (ofAdd (-z)) = φ (lower (-z)) * τ * φ (upper (z⁻¹ * (ν⁻¹ - 1))) := by
    intro z hz
    obtain ⟨t, ht⟩ := exists_chi_eq hχ z⁻¹ (inv_ne_zero hz)
    have h := hU t (ofAdd (-1))
    rw [ht, inv_inv, toAdd_ofAdd, mul_neg_one, hu1, conj_mul3, hlo, hup, hcomm, ht,
      inv_inv, mul_neg_one] at h
    exact h.symm
  -- additivity forces `ν = 1`
  have hκ : ν⁻¹ - 1 = 0 := by
    by_contra hκ
    set κ := ν⁻¹ - 1 with hκdef
    obtain ⟨w, hw⟩ := Infinite.exists_notMem_finset ({0, -1, κ⁻¹} : Finset ℂ)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw
    obtain ⟨hw0, hw1, hw2⟩ := hw
    have hw1' : 1 + w ≠ 0 := fun h => hw1 (by linear_combination h)
    have hs : 1 + κ * (-w) ≠ 0 := by
      intro h
      apply hw2
      field_simp
      linear_combination -h
    have hadd : U (ofAdd (-1)) * U (ofAdd (-w)) = U (ofAdd (-(1 + w))) := by
      rw [← map_mul, ← ofAdd_add]
      congr 2
      ring
    rw [hu1, huz w hw0, huz (1 + w) hw1'] at hadd
    set S := Units.mk0 (1 + κ * (-w)) hs with hSdef
    have hcell := congrArg φ (upper_mul_lower κ (-w) S (by rw [hSdef, Units.val_mk0]))
    simp only [map_mul] at hcell
    have hlhs : φ (lower (-1)) * τ * φ (upper κ) *
        (φ (lower (-w)) * τ * φ (upper (w⁻¹ * κ))) =
        φ (lower (-1 + ν⁻¹ * (-w / S))) * (τ * φ (diag S) * τ) *
          φ (upper (ν⁻¹ * (κ / S) + w⁻¹ * κ)) := by
      calc φ (lower (-1)) * τ * φ (upper κ) * (φ (lower (-w)) * τ * φ (upper (w⁻¹ * κ)))
          = φ (lower (-1)) * τ * (φ (upper κ) * φ (lower (-w))) * τ *
              φ (upper (w⁻¹ * κ)) := by group
        _ = φ (lower (-1)) * (τ * φ (lower (-w / S))) * φ (diag S) *
              (φ (upper (κ / S)) * τ) * φ (upper (w⁻¹ * κ)) := by rw [hcell]; group
        _ = _ := by rw [hτy, hxτ, phi_lower_add, phi_upper_add]; group
    rw [hlhs] at hadd
    have hσ : ∀ t, J t * (τ * φ (diag S) * τ) = (τ * φ (diag S) * τ) * J t := by
      intro t
      have h1 : J t * τ = τ * J t := by
        rw [hτdef, ← map_mul, mul_comm, map_mul]
      rw [← mul_assoc, ← mul_assoc, h1, mul_assoc τ, torus_mul_diag hup hlo, mul_assoc,
        mul_assoc, h1, ← mul_assoc, ← mul_assoc]
    have heq := lower_unique hχ hup hlo hinj hinj' t₀ hσ hadd
    have hS0 : (S : ℂ) ≠ 0 := S.ne_zero
    have key : ν⁻¹ * (-w) = -w * S := by
      have h' : ν⁻¹ * (-w / S) = -w := by linear_combination heq
      rw [mul_div_assoc', div_eq_iff hS0] at h'
      exact h'
    rw [hSdef, Units.val_mk0] at key
    have : κ * (1 + w) * w = 0 := by
      rw [hκdef]
      rw [hκdef] at key
      linear_combination (-1 : ℂ) * key
    rcases mul_eq_zero.mp this with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact hκ h
      · exact hw1' h
    · exact hw0 h
  -- with `ν = 1`, additivity at `-1 - 1` forces `τ = 1`
  have hν1 : ν⁻¹ = 1 := by linear_combination hκ
  have hu1' : U (ofAdd (-1)) = φ (lower (-1)) * τ := by
    rw [hu1, hκ, upper_zero', map_one, mul_one]
  have hu2 : U (ofAdd (-2)) = φ (lower (-2)) * τ := by
    rw [huz 2 two_ne_zero, hκ, mul_zero, upper_zero', map_one, mul_one]
  have hadd : U (ofAdd (-1)) * U (ofAdd (-1)) = U (ofAdd (-2)) := by
    rw [← map_mul, ← ofAdd_add]
    congr 2
    ring
  rw [hu1', hu2, mul_assoc, ← mul_assoc τ, hτy, hν1, one_mul, ← mul_assoc, ← mul_assoc,
    ← phi_lower_add, show (-1 : ℂ) + -1 = -2 by ring, mul_assoc] at hadd
  have h := mul_left_cancel hadd
  rw [mul_eq_right] at h
  exact h

end Hyp

end Abstract

end SimpleTitsUnique

/-! ### The pinned dual group -/

open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

variable (P) in
/-- The value `t(α_i^∨)` of a point `t` of the dual torus at the coroot `α_i^∨`. -/
def corootValue (i : I) : SplitDual F K T →* ℂˣ where
  toFun t := t (ofAdd (P.coroot i))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem corootValue_apply (i : I) (t : SplitDual F K T) :
    corootValue P i t = t (ofAdd (P.coroot i)) := rfl

/-- Every nonzero scalar is the value of a point of the dual torus at a coroot: take a square
root `r` of the scalar and the point `y ↦ r ^ ⟨α_i, y⟩`, using `⟨α_i, α_i^∨⟩ = 2`. -/
theorem corootValue_surjective (i : I) : Function.Surjective (corootValue P i) := by
  intro z
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (z : ℂ) two_pos
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact z.ne_zero (by rw [← hr]; ring)
  refine ⟨(zpowersHom ℂˣ (Units.mk0 r hr0)).comp
    (P.toLinearMap (P.root i)).toAddMonoidHom.toMultiplicative, ?_⟩
  rw [corootValue_apply]
  change (Units.mk0 r hr0) ^ (P.toLinearMap (P.root i) (P.coroot i)) = z
  rw [P.root_coroot_two i]
  apply Units.ext
  simp [hr]

variable (D : PinnedDualGroup P b L)

/-- The rank-one homomorphism `SL₂(ℂ) → GL_n(ℂ)` of the simple coroot `α_i^∨`: the matrix of the
homomorphism `SL₂ → Ĝ` built from the normalized simple root map and its negative partner. -/
def rootSL2Matrix {i : I} (hi : i ∈ b.support) : SpecialLinearGroup (Fin 2) ℂ →* ComplexGL L.n :=
  D.matrix.comp (SplitPinning.rootSL2 D.pinning.normalizedSimpleRootParametrizations
    (D.simpleIndex hi))

theorem rootSL2Matrix_upper {i : I} (hi : i ∈ b.support) (c : ℂ) :
    D.rootSL2Matrix hi (upper c) = D.rootEmbedding i (ofAdd c) := by
  rw [D.rootEmbedding_of_mem hi, rootSL2Matrix, MonoidHom.comp_apply, SplitPinning.rootSL2_upper,
    SplitPinning.rankData_xp]
  rfl

theorem rootSL2Matrix_lower {i : I} (hi : i ∈ b.support) (c : ℂ) :
    D.rootSL2Matrix hi (lower c) =
      D.matrix ((D.pinning.normalizedSimpleRootParametrizations (D.simpleIndex hi)).negPoint c) := by
  rw [rootSL2Matrix, MonoidHom.comp_apply, SplitPinning.rootSL2_lower, SplitPinning.rankData_xm]

/-- The matrix of the pinned lift is the image of the standard Weyl element of `SL₂`. -/
theorem matrix_titsPoint_eq {i : I} (hi : i ∈ b.support) :
    D.matrix (D.titsPoint hi) = D.rootSL2Matrix hi (upper 1 * lower (-1) * upper 1) := by
  have h := congrArg D.matrix (D.pinning.titsNormalizerPoint_eq_negPoint (D.simpleIndex hi))
  simp only [map_mul] at h
  refine h.trans ?_
  rw [← SimpleTitsUnique.lower_upper_lower, map_mul, map_mul, D.rootSL2Matrix_lower,
    D.rootSL2Matrix_upper, D.rootEmbedding_one hi]

/-- The negative root homomorphism attached to the pinned lift is the lower unipotent part of the
rank-one homomorphism. -/
theorem negRootEmbedding_eq {i : I} (hi : i ∈ b.support) (c : ℂ) :
    D.negRootEmbedding hi (ofAdd c) = D.rootSL2Matrix hi (lower c) := by
  rw [D.negRootEmbedding_apply hi, ← ofAdd_neg, ← D.rootSL2Matrix_upper hi,
    D.matrix_titsPoint_eq hi, mul_assoc,
    ← map_mul (D.rootSL2Matrix hi) (upper (-c)) (upper 1 * lower (-1) * upper 1),
    SimpleTitsUnique.upper_neg_mul_weyl,
    map_mul (D.rootSL2Matrix hi) (upper 1 * lower (-1) * upper 1) (lower c), inv_mul_cancel_left]

theorem rootSL2Matrix_conj_upper {i : I} (hi : i ∈ b.support) (t : SplitDual F K T) (c : ℂ) :
    D.torusEmbedding t * D.rootSL2Matrix hi (upper c) * (D.torusEmbedding t)⁻¹ =
      D.rootSL2Matrix hi (upper ((t (ofAdd (P.coroot i)) : ℂ) * c)) := by
  rw [D.rootSL2Matrix_upper, D.rootSL2Matrix_upper, (D.isDualRootHom hi).2 t (ofAdd c),
    toAdd_ofAdd]

theorem rootSL2Matrix_conj_lower {i : I} (hi : i ∈ b.support) (t : SplitDual F K T) (c : ℂ) :
    D.torusEmbedding t * D.rootSL2Matrix hi (lower c) * (D.torusEmbedding t)⁻¹ =
      D.rootSL2Matrix hi (lower ((t (ofAdd (P.coroot i)) : ℂ)⁻¹ * c)) := by
  rw [← D.negRootEmbedding_eq, ← D.negRootEmbedding_eq,
    (D.isDualRootHom_negRootEmbedding hi).2 t (ofAdd c), toAdd_ofAdd, ofAdd_neg, map_inv,
    Units.val_inv_eq_inv_val]

theorem rootSL2Matrix_upper_inj {i : I} (hi : i ∈ b.support) (c c' : ℂ)
    (h : D.rootSL2Matrix hi (upper c) = D.rootSL2Matrix hi (upper c')) : c = c' := by
  rw [D.rootSL2Matrix_upper, D.rootSL2Matrix_upper] at h
  exact ofAdd.injective (D.rootEmbedding_injective hi h)

theorem rootSL2Matrix_lower_inj {i : I} (hi : i ∈ b.support) (c c' : ℂ)
    (h : D.rootSL2Matrix hi (lower c) = D.rootSL2Matrix hi (lower c')) : c = c' := by
  rw [← D.negRootEmbedding_eq, ← D.negRootEmbedding_eq, D.negRootEmbedding_apply,
    D.negRootEmbedding_apply] at h
  have h' : D.rootEmbedding i (ofAdd c)⁻¹ = D.rootEmbedding i (ofAdd c')⁻¹ :=
    mul_left_cancel (mul_right_cancel h)
  exact ofAdd.injective (inv_injective (D.rootEmbedding_injective hi h'))

/-- If the centralizer of the dual torus in the dual group is the torus, every dual simple Tits
element of a simple coroot is the matrix of the pinned lift of the simple reflection. -/
theorem eq_matrix_titsPoint (hC : PinnedDualGroup.CentralizerStatement.{u, v, w})
    {i : I} (hi : i ∈ b.support) {m : ComplexGL L.n}
    (hm : IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding i m) :
    m = D.matrix (D.titsPoint hi) := by
  obtain ⟨U, hU, hmU, hmconj⟩ := hm
  -- `m₀⁻¹ m` centralizes the torus, where `m₀` is the matrix of the pinned lift
  have hcomm : ∀ t, (D.matrix (D.titsPoint hi))⁻¹ * m * D.torusEmbedding t =
      D.torusEmbedding t * ((D.matrix (D.titsPoint hi))⁻¹ * m) := by
    intro t
    have h3 : m * D.torusEmbedding t * m⁻¹ = D.matrix (D.titsPoint hi) * D.torusEmbedding t *
        (D.matrix (D.titsPoint hi))⁻¹ :=
      (hmconj t).trans (D.titsPoint_conj_torusEmbedding hi t).symm
    calc (D.matrix (D.titsPoint hi))⁻¹ * m * D.torusEmbedding t
        = (D.matrix (D.titsPoint hi))⁻¹ * (m * D.torusEmbedding t * m⁻¹) * m := by group
      _ = (D.matrix (D.titsPoint hi))⁻¹ * (D.matrix (D.titsPoint hi) * D.torusEmbedding t *
            (D.matrix (D.titsPoint hi))⁻¹) * m := by rw [h3]
      _ = D.torusEmbedding t * ((D.matrix (D.titsPoint hi))⁻¹ * m) := by group
  have hmem : ((D.matrix (D.titsPoint hi))⁻¹ * m, (1 : W)) ∈ L.group := by
    have h0 : D.matrix (D.titsPoint hi) ∈ L.dual := D.matrix_mem_group _
    have hx : ∀ c, D.rootEmbedding i c ∈ L.dual := fun c => (D.isDualRootHom hi).1 c
    have hu : ∀ c, U c ∈ L.dual := fun c => hU.1 c
    have hm' : m ∈ L.dual := by
      rw [hmU]
      exact L.dual.mul_mem (L.dual.mul_mem (hx _) (hu _)) (hx _)
    exact L.dual.mul_mem (L.dual.inv_mem h0) hm'
  obtain ⟨t₀, ht₀⟩ := MonoidHom.mem_range.mp (hC F K T I P b W L D _ hmem hcomm)
  have hmt : m = D.matrix (D.titsPoint hi) * D.torusEmbedding t₀ := by
    rw [ht₀, mul_inv_cancel_left]
  have hU' : ∀ t c, D.torusEmbedding t * U c * (D.torusEmbedding t)⁻¹ =
      U (ofAdd (((corootValue P i t : ℂˣ) : ℂ)⁻¹ * toAdd c)) := by
    intro t c
    rw [hU.2 t c, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val, corootValue_apply]
  have hm₁ : D.rootSL2Matrix hi (upper 1 * lower (-1) * upper 1) * D.torusEmbedding t₀ =
      D.rootSL2Matrix hi (upper 1) * U (ofAdd (-1)) * D.rootSL2Matrix hi (upper 1) := by
    rw [← D.matrix_titsPoint_eq hi, ← hmt, hmU, D.rootSL2Matrix_upper]
  have h1 : D.torusEmbedding t₀ = 1 :=
    SimpleTitsUnique.torus_eq_one (J := D.torusEmbedding) (φ := D.rootSL2Matrix hi)
      (χ := corootValue P i) (hχ := corootValue_surjective i)
      (hup := fun t c => D.rootSL2Matrix_conj_upper hi t c)
      (hlo := fun t c => D.rootSL2Matrix_conj_lower hi t c)
      (hinj := D.rootSL2Matrix_upper_inj hi) (hinj' := D.rootSL2Matrix_lower_inj hi)
      U hU' t₀ hm₁
  rw [hmt, h1, mul_one]

end PinnedDualGroup

/-- **Uniqueness of the dual simple Tits elements**, given the centralizer of the dual torus:
a dual simple Tits element of a simple coroot is the matrix of the pinned lift of the simple
reflection, whichever admitted negative root homomorphism it is built from. -/
theorem PinnedDualGroup.simpleTitsUnique_of_centralizer
    (hC : PinnedDualGroup.CentralizerStatement.{u, v, w}) :
    PinnedDualGroup.SimpleTitsUniqueStatement.{u, v, w} := by
  intro F K _ _ _ T I P b W _ L D i hi m m' hm hm'
  rw [D.eq_matrix_titsPoint hC hi hm, D.eq_matrix_titsPoint hC hi hm']

/-- **Uniqueness of the dual simple Tits elements**: for every pinned dual group and every simple
index, two dual simple Tits elements are equal, whichever admitted negative root homomorphisms
they are built from. The centralizer hypothesis of `simpleTitsUnique_of_centralizer` is
discharged by `PinnedDualGroup.centralizer`. -/
theorem PinnedDualGroup.simpleTitsUnique : PinnedDualGroup.SimpleTitsUniqueStatement.{u, v, w} :=
  PinnedDualGroup.simpleTitsUnique_of_centralizer PinnedDualGroup.centralizer.{u, v, w}

end Langlands.Endoscopy.Cover
