import Langlands.Endoscopy.Real.CompactBinaryDualStatement
import Langlands.Endoscopy.Real.RealEllipticCohomologyStatement
import Mathlib.Analysis.Calculus.Deriv.Basic

/-! # Absolute transfer on the compact real binary torus -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal Weil.Archimedean RealWeil

namespace CompactBinary

/-- On a complex torus of dimension one the adjoint representation is the differential
of conjugation in the open coordinate on the complex line. -/
def AdjointWeight (α : ℂˣ →* ℂˣ) : Prop :=
  ∃ v : ℂ, v ≠ 0 ∧ ∀ t : ℂˣ,
    deriv (fun x : ℂ => t.val * x * (t⁻¹).val) 1 * v = (α t).val * v

/-- No nontrivial weight occurs, hence there are no root factors. -/
theorem adjointWeight_trivial {α : ℂˣ →* ℂˣ} (h : AdjointWeight α) : α = 1 := by
  obtain ⟨v, hv, hw⟩ := h
  refine MonoidHom.ext fun t => Units.ext ?_
  have he : (fun x : ℂ => t.val * x * (t⁻¹).val) = id := by
    funext x
    rw [mul_comm _ x, mul_assoc, Units.mul_inv, mul_one, id_eq]
  specialize hw t
  rw [he, deriv_id] at hw
  exact (mul_right_cancel₀ hv hw).symm

/-- Inversion acts by negation on the complexified character lattice. -/
theorem invariant_character_space : {x : ℂ | -x = x} = {0} := by
  ext x
  change -x = x ↔ x = 0
  constructor
  · intro h
    have ht : (2 : ℂ) * x = 0 := by rw [two_mul]; exact neg_eq_iff_add_eq_zero.mp h
    exact (mul_eq_zero.mp ht).resolve_left two_ne_zero
  · rintro rfl; exact neg_zero

/-- The geometric class for the sign cocycle `z` and a point `t`. -/
def invariant (z : ℤˣ) (t : Circle) : EllipticCohomology.H1 0 :=
  EllipticCohomology.classOf 0 (EllipticCohomology.representative 0 (fun _ => z, fun _ => t))

/-- The sign coordinate gives the class of a pure twist. -/
def twistClass : ℤˣ →* EllipticCohomology.H1 0 where
  toFun z := EllipticCohomology.comparison 0 (fun _ => z, 1)
  map_one' := (EllipticCohomology.comparison 0).map_one
  map_mul' x y := by
    rw [← map_mul]
    simp
    rfl

theorem invariant_eq (z : ℤˣ) (t : Circle) : invariant z t = twistClass z := by
  unfold invariant
  rw [EllipticCohomology.class_representative]
  exact congrArg (EllipticCohomology.comparison 0) (Prod.ext rfl (funext fun i => Fin.elim0 i))

theorem twistClass_bijective (hg : RealEllipticCohomologyStatement) :
    Function.Bijective twistClass := by
  constructor
  · intro x y h
    have he : (fun _ : Half 0 => x) = fun _ => y := congrArg Prod.fst ((hg 0).1 h)
    exact congrFun he none
  · intro a
    obtain ⟨⟨s, u⟩, rfl⟩ := (hg 0).2 a
    refine ⟨s none, congrArg (EllipticCohomology.comparison 0) (Prod.ext ?_ ?_)⟩
    · funext i
      cases i with
      | some i => exact Fin.elim0 i
      | none => rfl
    · exact funext fun i => Fin.elim0 i

/-- Bicharacters on the geometric and dual groups. -/
abbrev Pairing := EllipticCohomology.H1 0 →* Dual.H1 →* ℂˣ

/-- Both groups identify with the full character group on the opposite side. -/
def Perfect (P : Pairing) : Prop := Function.Bijective P ∧ Function.Bijective P.flip

/-- Evaluation of characters of the geometric sign at its generator. -/
def evaluateNegative : (ℤˣ →* ℂˣ) →* Dual.fixed where
  toFun ξ := ⟨ξ (-1), by
    change ξ (-1) ^ 2 = 1
    rw [← map_pow, neg_one_sq, map_one]⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem evaluateNegative_bijective : Function.Bijective evaluateNegative := by
  constructor
  · intro ξ η h
    apply MonoidHom.ext
    intro s
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
    · exact congrArg Subtype.val h
  · intro t
    rcases (Dual.mem_fixed_iff t.val).mp t.property with h | h
    · exact ⟨1, Subtype.ext h.symm⟩
    · refine ⟨Units.map (Int.castRingHom ℂ).toMonoidHom, Subtype.ext ?_⟩
      rw [h]
      apply Units.ext
      change (((-1 : ℤˣ) : ℤ) : ℂ) = ((-1 : ℂˣ) : ℂ)
      simp

/-- The torus specialization of the absolute Artin-normalized factor (4.9.2).
Only the reciprocal of the cohomological pairing remains. -/
def absolute (P : Pairing) (z : ℤˣ) (t : Circle) (k : Dual.H1) : ℂˣ :=
  (P (invariant z t) k)⁻¹

theorem absolute_trivial (P : Pairing) (t : Circle) (k : Dual.H1) :
    absolute P 1 t k = 1 := by
  rw [absolute, invariant_eq, map_one, map_one, MonoidHom.one_apply, inv_one]

theorem absolute_mul (P : Pairing) (z : ℤˣ) (t : Circle) (k l : Dual.H1) :
    absolute P z t (k * l) = absolute P z t k * absolute P z t l := by
  rw [absolute, map_mul, mul_inv]; rfl

/-- The spectral class is independent of the chosen multiplicative chart, provided the
normalized sign detects classes. -/
theorem aZero_independent (hd : CompactBinaryDualStatement) {χ : RealWeil →* ℤˣ}
    (hj : χ j = -1) (φ : OrthogonalSection 0 χ) (s : Dual.Outer φ) (e f : ℂˣ ≃* dual 0) :
    Dual.aZero e φ hj s = Dual.aZero f φ hj s := by
  let u := Dual.sign (Dual.aZero e φ hj s)
  let v := Dual.sign (Dual.aZero f φ hj s)
  have he : e u.val = f v.val := by
    change e (Dual.sign (Dual.aZero e φ hj s)).val = f (Dual.sign (Dual.aZero f φ hj s)).val
    rw [Dual.aZero_sign, Dual.aZero_sign, Dual.discrepancy, Dual.discrepancy, map_mul, map_inv,
      map_mul, map_inv, e.apply_symm_apply, f.apply_symm_apply, e.apply_symm_apply, f.apply_symm_apply]
  have hu : u.val = 1 ↔ v.val = 1 := by
    rw [← e.injective.eq_iff, ← f.injective.eq_iff (a := v.val), map_one, map_one, he]
  apply hd.1.1
  apply Subtype.ext
  change u.val = v.val
  rcases (Dual.mem_fixed_iff _).mp u.property with h | h
  · exact h.trans (hu.mp h).symm
  · rcases (Dual.mem_fixed_iff _).mp v.property with k | k
    · exact (hu.mpr k).trans k.symm
    · exact h.trans k.symm

/-- The spectral class of an actual outer element in the orthogonal realization. -/
def fullClass {χ : RealWeil →* ℤˣ} (hj : χ j = -1) (e : ℂˣ ≃* dual 0)
    (φ : OrthogonalSection 0 χ) (s : fullParameterCentralizer φ.toFull)
    (hs : parameterComponent φ.toFull s = -1) : Dual.H1 :=
  Dual.aZero e φ hj (Dual.outer_exists φ s hs).choose

theorem fullClass_independent (hd : CompactBinaryDualStatement) {χ : RealWeil →* ℤˣ}
    (hj : χ j = -1) (φ : OrthogonalSection 0 χ) (s : fullParameterCentralizer φ.toFull)
    (hs : parameterComponent φ.toFull s = -1) (e f : ℂˣ ≃* dual 0) :
    fullClass hj e φ s hs = fullClass hj f φ s hs :=
  aZero_independent hd hj φ _ e f

end CompactBinary

open CompactBinary

/-- Perfect duality on these two finite groups is unique. For the nontrivial pure
twist the absolute factor reads the normalized dual sign. -/
def CompactBinaryFactorStatement : Prop :=
  (∃! P : Pairing, Perfect P) ∧
  ∀ P : Pairing, Perfect P → ∀ (z : ℤˣ) (t : Circle) (k : Dual.H1),
    absolute P z t k = if z = 1 then 1 else (Dual.sign k).val

open SemidirectProduct

/-- For the negative twist the factor times the reflection gives the full element in
the basis in which the parameter is the canonical splitting. -/
theorem CompactBinaryFactorStatement.negative (hf : CompactBinaryFactorStatement)
    (hd : CompactBinaryDualStatement) {χ : RealWeil →* ℤˣ} (hj : χ j = -1)
    (e : ℂˣ ≃* dual 0) (φ : OrthogonalSection 0 χ) (hu : φ.Stable)
    (s : fullParameterCentralizer φ.toFull) (hs : parameterComponent φ.toFull s = -1)
    (h : dual 0) (hh : ∀ w, inl h * φ.val w = inr w * inl h)
    (P : Pairing) (hp : Perfect P) (t : Circle) :
    assemble 0 (1 : ℂˣ) ⟨e (absolute P (-1) t (fullClass hj e φ s hs)), -1⟩ =
      h.val * s.val * h.val⁻¹ := by
  let y := (Dual.outer_exists φ s hs).choose
  have hy : assemble 0 (1 : ℂˣ) ⟨y.val, -1⟩ = s.val := (Dual.outer_exists φ s hs).choose_spec.1
  rw [hf.2 P hp, ite_eq_right (by decide : (-1 : ℤˣ) ≠ 1), fullClass, (hd.2 hj e φ hu).2 h hh]
  let A : dual 0 ⋊[dualAction 0] ℤˣ →* full 0 (1 : ℂˣ) := assemble 0 (1 : ℂˣ)
  have left (x : dual 0) : A (inl x) = x.val := by
    change x.val * component 0 (1 : ℂˣ) 1 = _
    rw [map_one, mul_one]
  have he : (inl h * (⟨y.val, -1⟩ : dual 0 ⋊[dualAction 0] ℤˣ) * inl h⁻¹) =
      ⟨h * y.val * dualAction 0 (-1) h⁻¹, -1⟩ := by
    apply SemidirectProduct.ext <;> simp
  have hm := congrArg A he
  rw [map_mul, map_mul, left, left, Subgroup.coe_inv, show A ⟨y.val, -1⟩ = s.val from hy] at hm
  exact hm.symm

end Langlands.Endoscopy.Real
