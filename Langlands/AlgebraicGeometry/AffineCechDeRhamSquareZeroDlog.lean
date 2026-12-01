import Langlands.AlgebraicGeometry.AffineCechDeRhamFirstChern
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroHomotopy

/-! # Logarithmic differentials and a square-zero ideal -/

universe u

noncomputable section

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R B] {I : Ideal R}

/-- The additive coordinate `u - 1` of a unit congruent to one. -/
def unitDelta (v : Bˣ) : B := (v : B) - 1

lemma map_unitDelta (φ : A →ₐ[R] B) (v : Aˣ) :
    φ (unitDelta v) = unitDelta (Units.map φ.toRingHom.toMonoidHom v) := by
  simp only [unitDelta, map_sub, map_one, Units.coe_map]
  rfl

lemma unitDelta_ratio_mem (v w : Bˣ) (h : (v : B) - (w : B) ∈ I.map (algebraMap R B)) :
    unitDelta (v * w⁻¹) ∈ I.map (algebraMap R B) := by
  have hm := (I.map (algebraMap R B)).mul_mem_right ((w⁻¹ : Bˣ) : B) h
  rwa [sub_mul, Units.mul_inv, ← Units.val_mul] at hm

lemma unitDelta_mul (hI : I * I = ⊥) (v w : Bˣ)
    (hv : unitDelta v ∈ I.map (algebraMap R B))
    (hw : unitDelta w ∈ I.map (algebraMap R B)) :
    unitDelta (v * w) = unitDelta v + unitDelta w := by
  have hm := extendedIdeal_mul_eq_zero hI hv hw
  simp only [unitDelta, Units.val_mul] at hm ⊢
  linear_combination hm

lemma unitDelta_ratio_swap (hI : I * I = ⊥) (v w : Bˣ)
    (h : (v : B) - (w : B) ∈ I.map (algebraMap R B)) :
    unitDelta (v * w⁻¹) = -unitDelta (w * v⁻¹) := by
  have h' : (w : B) - (v : B) ∈ I.map (algebraMap R B) := by
    rw [← neg_sub]
    exact Submodule.neg_mem _ h
  have hmul : (v * w⁻¹) * (w * v⁻¹) = 1 := by
    simp [mul_assoc]
  have he := unitDelta_mul hI (v * w⁻¹) (w * v⁻¹)
    (unitDelta_ratio_mem v w h) (unitDelta_ratio_mem w v h')
  rw [hmul, show unitDelta (1 : Bˣ) = 0 by simp [unitDelta]] at he
  exact eq_neg_of_add_eq_zero_left he.symm

lemma dlog_eq_d_unitDelta (hI : I * I = ⊥) (v : Bˣ)
    (hv : unitDelta v ∈ I.map (algebraMap R B)) :
    dlog (R := R) v = dZero R B (unitDelta v) := by
  let ω := dZero R B (unitDelta v)
  have h' : ((v : B) - 1) • ω = 0 := smul_dZero_eq_zero hI hv hv
  rw [sub_smul, one_smul] at h'
  have hfix : (v : B) • ω = ω := sub_eq_zero.mp h'
  have hd : dZero R B (v : B) = ω := by
    change _ = dZero R B ((v : B) - 1)
    rw [map_sub, show dZero R B 1 = 0 from (KaehlerDifferential.D R B).map_one_eq_zero, sub_zero]
  change ((v⁻¹ : Bˣ) : B) • dZero R B (v : B) = ω
  rw [hd]
  calc
    _ = ((v⁻¹ : Bˣ) : B) • ((v : B) • ω) := congrArg (fun x => ((v⁻¹ : Bˣ) : B) • x) hfix.symm
    _ = _ := by rw [smul_smul, Units.inv_mul, one_smul]

lemma dlog_sub_eq_d_unitDelta (hI : I * I = ⊥) (v w : Bˣ)
    (h : (v : B) - (w : B) ∈ I.map (algebraMap R B)) :
    dlog (R := R) v - dlog w = dZero R B (unitDelta (v * w⁻¹)) := by
  rw [← dlog_eq_d_unitDelta hI _ (unitDelta_ratio_mem v w h), dlog_mul, dlog_inv, sub_eq_add_neg]

/-- The contraction of a logarithmic differential is the additive coordinate of the ratio
of the two pulled-back units. -/
lemma contractDifferenceOne_dlog (f g : A →ₐ[R] B) (hI : I * I = ⊥)
    (hfg : ∀ a, f a - g a ∈ I.map (algebraMap R B)) (v : Aˣ) :
    contractDifferenceOne f g hI hfg (dlog (R := R) v) =
      unitDelta (Units.map f.toRingHom.toMonoidHom v * (Units.map g.toRingHom.toMonoidHom v)⁻¹) := by
  let fv := Units.map f.toRingHom.toMonoidHom v
  let gv := Units.map g.toRingHom.toMonoidHom v
  rw [unitDelta_ratio_swap hI fv gv (hfg v), dlog, contractDifferenceOne_smul_d]
  change ((fv⁻¹ : Bˣ) : B) * ((fv : B) - (gv : B)) = -unitDelta (gv * fv⁻¹)
  rw [mul_sub, Units.inv_mul, unitDelta, Units.val_mul, neg_sub, mul_comm (gv : B)]

/-- The additive ratio along two consecutive edges differs from the ratio along the
long edge by the additive ratio for changing the pullback on the second edge. -/
lemma unitDelta_cocycle (hI : I * I = ⊥) (x₀₁ x₁₂ x₀₂ y₀₁ y₁₂ y₀₂ y'₁₂ : Bˣ)
    (hx : x₀₁ * x₁₂ = x₀₂) (hy : y₀₁ * y₁₂ = y₀₂)
    (h₀₁ : (x₀₁ : B) - (y₀₁ : B) ∈ I.map (algebraMap R B))
    (h₁₂ : (x₁₂ : B) - (y'₁₂ : B) ∈ I.map (algebraMap R B))
    (h₀₂ : (x₀₂ : B) - (y₀₂ : B) ∈ I.map (algebraMap R B))
    (h₁₂' : (y'₁₂ : B) - (y₁₂ : B) ∈ I.map (algebraMap R B)) :
    unitDelta (x₁₂ * y'₁₂⁻¹) - unitDelta (x₀₂ * y₀₂⁻¹) + unitDelta (x₀₁ * y₀₁⁻¹) =
      -unitDelta (y'₁₂ * y₁₂⁻¹) := by
  have hp : (x₀₁ * y₀₁⁻¹) * (x₁₂ * y'₁₂⁻¹) = (x₀₂ * y₀₂⁻¹) * (y₁₂ * y'₁₂⁻¹) := calc
    _ = (x₀₁ * x₁₂) * (y₀₁⁻¹ * y'₁₂⁻¹) := by ac_rfl
    _ = (x₀₂ * (y₀₁⁻¹ * y'₁₂⁻¹)) * (y₁₂⁻¹ * y₁₂) := by rw [hx, inv_mul_cancel, mul_one]
    _ = (x₀₂ * (y₀₁⁻¹ * y₁₂⁻¹)) * (y₁₂ * y'₁₂⁻¹) := by ac_rfl
    _ = _ := by rw [← mul_inv, hy]
  have h₁₂'' : (y₁₂ : B) - (y'₁₂ : B) ∈ I.map (algebraMap R B) := by
    rw [← neg_sub]
    exact Submodule.neg_mem _ h₁₂'
  have he := congrArg unitDelta hp
  rw [unitDelta_mul hI _ _ (unitDelta_ratio_mem _ _ h₀₁) (unitDelta_ratio_mem _ _ h₁₂),
    unitDelta_mul hI _ _ (unitDelta_ratio_mem _ _ h₀₂) (unitDelta_ratio_mem _ _ h₁₂''),
    unitDelta_ratio_swap hI y₁₂ y'₁₂ h₁₂''] at he
  linear_combination he

end Langlands.AlgebraicGeometry.AffineCechDeRham.RelativeForms
