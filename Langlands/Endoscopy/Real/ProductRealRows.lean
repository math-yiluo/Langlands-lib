import Langlands.Endoscopy.Real.ProductRealPlane
import Langlands.Endoscopy.Real.ProductFiniteModel

/-! # Canonical real rows for the product globalization -/

noncomputable section
set_option autoImplicit false
open scoped Classical NumberField Matrix

namespace Langlands.Endoscopy.Real.ProductGlobalization

open Parameter Weil.Archimedean GeneralLinear

namespace RealPlane

/-- The unit complex number with the argument of `z`, raised to `k`. -/
def angular (k : ℕ) : ComplexWeil →ₜ* ℂˣ where
  toFun z := Units.mk0 (((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k)
    (pow_ne_zero k (div_ne_zero z.ne_zero (Complex.ofReal_ne_zero.mpr
      (norm_ne_zero_iff.mpr z.ne_zero))))
  map_one' := by ext; simp
  map_mul' z w := by
    apply Units.ext
    simp only [Units.val_mk0, Units.val_mul, norm_mul, Complex.ofReal_mul,
      mul_div_mul_comm, mul_pow]
  continuous_toFun := by
    have hc : Continuous fun z : ℂˣ => ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k :=
      (Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm)
        (fun z => Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero))).pow k
    apply Units.continuous_iff.mpr
    exact ⟨hc, hc.inv₀ fun z => pow_ne_zero k (div_ne_zero z.ne_zero
      (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)))⟩

theorem angular_apply (k : ℕ) (z : ComplexWeil) :
    (angular k z : ℂ) = ((z : ℂ) / (‖(z : ℂ)‖ : ℂ)) ^ k := rfl

theorem angular_star (k : ℕ) (z : ComplexWeil) : angular k (star z) = (angular k z)⁻¹ := by
  apply Units.ext
  rw [Units.val_inv_eq_inv_val, angular_apply, angular_apply, Units.coe_star, norm_star,
    ← inv_pow, inv_div]
  congr 1
  rw [div_eq_div_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr z.ne_zero)) z.ne_zero,
    mul_comm, ← sq, ← Complex.ofReal_pow, Complex.sq_norm, ← Complex.mul_conj]
  rfl

theorem angular_model (k : ℕ) :
    Model .orthogonal k (lClassOf (parameter (angular k))) := by
  refine ⟨parameter (angular k), rfl, ?_, ?_⟩
  · intro z
    dsimp only [parameter]
    rw [gl_complex, angular_star, Units.val_inv_eq_inv_val, angular_apply]
  · dsimp only [parameter]
    rw [gl_j, angular_apply]
    simp

end RealPlane

namespace RealLine

/-- The character inflated from the component group. -/
def sign (ε : ℤˣ) : RealWeil →ₜ* ℂˣ where
  toFun w := if w.parity then Units.map (Int.castRingHom ℂ).toMonoidHom ε else 1
  map_one' := rfl
  map_mul' x y := by
    apply Units.ext
    rw [RealWeil.parity_mul]
    rcases Int.units_eq_one_or ε with rfl | rfl <;> cases x.parity <;> cases y.parity <;> simp
  continuous_toFun := (continuous_of_discreteTopology
    (f := fun b : Bool => if b then Units.map (Int.castRingHom ℂ).toMonoidHom ε else 1)).comp
      RealWeil.continuous_parity

def gl (ε : ℤˣ) : RealWeil →* ComplexGL 1 :=
  Iwasawa.diagonalUnits.comp (MonoidHom.pi fun _ => (sign ε).toMonoidHom)

theorem isL (ε : ℤˣ) : IsL (k := .archimedean) (W := RealWeil) (gl ε) := by
  refine ⟨fun w => BaseChange.isSemisimple_toLin'_diagonal
    (fun _ : Fin 1 => (sign ε w : ℂ)), ?_, ?_⟩
  · exact (continuous_diagonalUnits 1 (K := ℂ)).comp
      (continuous_pi fun _ => (sign ε).continuous)
  · intro i j
    refine ⟨MvPolynomial.C ((gl ε 1).val i j), fun _ => ?_⟩
    rw [MvPolynomial.eval_C]
    rfl

def parameter (ε : ℤˣ) : LRep .archimedean RealWeil 1 := ⟨gl ε, isL ε⟩

theorem model (ε : ℤˣ) (k : ℕ) : Model (.line ε) k (lClassOf (parameter ε)) := by
  refine ⟨parameter ε, rfl, fun z => ?_, rfl⟩
  change Iwasawa.diagonalUnits (1 : Fin 1 → ℂˣ) = 1
  exact map_one _

end RealLine

/-- The specified matrix model as an actual class, including at weight zero. -/
def realRow : (c : Kind) → ℕ → RealLabels c.rank
  | .line ε, _ => lClassOf (RealLine.parameter ε)
  | .orthogonal, k | .symplectic, k => lClassOf (RealPlane.parameter (RealPlane.angular k))

theorem realRow_model (c : Kind) (k : ℕ) : Model c k (realRow c k) := by
  cases c with
  | line ε => exact RealLine.model ε k
  | orthogonal | symplectic => exact RealPlane.angular_model k

theorem model_iff (c : Kind) (k : ℕ) (x : RealLabels c.rank) :
    Model c k x ↔ x = realRow c k :=
  ⟨fun h => h.unique (realRow_model c k), fun h => h.symm ▸ realRow_model c k⟩

variable (s : Shape) (k : s.I → ℕ)

def realRows : Rows s RealLabels := fun i => realRow (s.kind i) (k i)

def realSum : RealSum := assemble (realRows s k)

theorem realSum_weightModel : WeightModel s k (realSum s k) :=
  ⟨realRows s k, rfl, fun i => realRow_model (s.kind i) (k i)⟩

theorem weightModel_iff (x : RealSum) : WeightModel s k x ↔ x = realSum s k :=
  ⟨fun h => h.unique (realSum_weightModel s k), fun h => h.symm ▸ realSum_weightModel s k⟩

namespace CM.Realized

open Global
open NumberField (IsCMField IsTotallyReal)

universe u w
variable {E K : Type u} [Field E] [NumberField E] [IsCMField E]
  [Field K] [NumberField K] [IsTotallyReal K]
  {s : Shape} {D : RealData.{w} s} {P : Problem D} {u₀ : InfinitePlace K}
  {e : InfinitePlace E ≃ InfinitePlace K} {n : ℕ} {B : Axis E} {χ : HeckeCharacter E}

omit [IsTotallyReal K] [NumberField K] in
/-- The CM induction has the canonical class at the prescribed weight at every place. -/
theorem realRow_eq (i : Orthogonal s) (h : Realized (exponents P u₀ e n i.1) B χ)
    (v : InfinitePlace E) :
    realRow .orthogonal (if e v = u₀ then P.initial i.1 else P.scaled n i.1) =
      lClassOf (RealPlane.parameter (complexComponent v χ)) := by
  rw [← twice_exponents v P u₀ e n i]
  exact (h.model_iff v _).mp (realRow_model _ _)

end CM.Realized
end Langlands.Endoscopy.Real.ProductGlobalization
