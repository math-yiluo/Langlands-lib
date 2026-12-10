import Langlands.Representation.RealReductive.ReflectionLatticeObstruction
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Logarithmic coordinates for the torus of a root reflection -/

noncomputable section

set_option autoImplicit false

open scoped ComplexConjugate Matrix TensorProduct

namespace Langlands.RealReductive

universe u v v'

private def complexUnitExp : Multiplicative ℂ →* ℂˣ where
  toFun z := Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero _)
  map_one' := Units.ext Complex.exp_zero
  map_mul' z z' := Units.ext (Complex.exp_add (x := z.toAdd) (y := z'.toAdd))

/-- The exponential in each coordinate of a split complex torus. -/
def complexTorusExp (r : ℕ) : Multiplicative (Fin r → ℂ) →* (Fin r → ℂˣ) where
  toFun z i := complexUnitExp (Multiplicative.ofAdd (z.toAdd i))
  map_one' := funext fun _ => complexUnitExp.map_one
  map_mul' z z' := funext fun i => complexUnitExp.map_mul
    (Multiplicative.ofAdd (z.toAdd i)) (Multiplicative.ofAdd (z'.toAdd i))

private theorem complexTorusExp_surjective (r : ℕ) : Function.Surjective (complexTorusExp r) := by
  intro t
  refine ⟨Multiplicative.ofAdd (fun i => Complex.log (t i : ℂ)), funext fun i => ?_⟩
  apply Units.ext
  exact Complex.exp_log (Units.ne_zero (t i))

private def complexTorusPeriod (r : ℕ) : (Fin r → ℤ) →+ (Fin r → ℂ) where
  toFun a i := (a i : ℂ) * (2 * Real.pi * Complex.I)
  map_zero' := by ext i; simp
  map_add' a b := by ext i; simp [add_mul]

private theorem complexTorusPeriod_injective (r : ℕ) :
    Function.Injective (complexTorusPeriod r) := by
  intro a b h
  have hπ : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  funext i
  have hi := congrFun h i
  change (a i : ℂ) * (2 * Real.pi * Complex.I) = (b i : ℂ) * (2 * Real.pi * Complex.I) at hi
  exact_mod_cast mul_right_cancel₀ hπ hi

private theorem complexTorusExp_eq_one_iff {r : ℕ} (z : Fin r → ℂ) :
    complexTorusExp r (Multiplicative.ofAdd z) = 1 ↔ ∃ k, complexTorusPeriod r k = z := by
  constructor
  · intro h
    have hz (i : Fin r) : Complex.exp (z i) = 1 := congrArg Units.val (congrFun h i)
    choose k hk using fun i => Complex.exp_eq_one_iff.mp (hz i)
    exact ⟨k, funext fun i => (hk i).symm⟩
  · rintro ⟨k, rfl⟩
    funext i
    apply Units.ext
    exact Complex.exp_int_mul_two_pi_mul_I (k i)

private theorem complexTorusExp_half_period {r : ℕ} (a : Fin r → ℤ) :
    complexTorusExp r (Multiplicative.ofAdd ((1 / 2 : ℝ) • complexTorusPeriod r a)) =
      fun i => (-1 : ℂˣ) ^ a i := by
  funext i
  apply Units.ext
  change Complex.exp ((1 / 2 : ℝ) • ((a i : ℂ) * (2 * Real.pi * Complex.I))) = ((-1 : ℂˣ) ^ a i : ℂˣ).val
  rw [show (1 / 2 : ℝ) • ((a i : ℂ) * (2 * Real.pi * Complex.I)) =
      (a i : ℂ) * ((Real.pi : ℂ) * Complex.I) by simp [Algebra.smul_def]; ring,
    Complex.exp_int_mul, Complex.exp_pi_mul_I]
  simp

variable {r : ℕ}

private abbrev complexMatrix (S : Matrix (Fin r) (Fin r) ℤ) : Matrix (Fin r) (Fin r) ℂ :=
  S.map (Int.castRingHom ℂ)

private def complexTorusConjugation (S : Matrix (Fin r) (Fin r) ℤ) :
    (Fin r → ℂ) →ₗ[ℝ] (Fin r → ℂ) :=
  ((complexMatrix S).mulVecLin.restrictScalars ℝ).comp
    (LinearMap.pi fun i => Complex.conjAe.toLinearEquiv.toLinearMap.comp (LinearMap.proj i))

private theorem complexTorusConjugation_apply (S : Matrix (Fin r) (Fin r) ℤ) (z : Fin r → ℂ) :
    complexTorusConjugation S z = complexMatrix S *ᵥ (fun i => conj (z i)) := rfl

private theorem complexTorusConjugation_involutive (S : Matrix (Fin r) (Fin r) ℤ)
    (hS : S * S = 1) (z : Fin r → ℂ) :
    complexTorusConjugation S (complexTorusConjugation S z) = z := by
  have hprod : complexMatrix S * complexMatrix S = 1 := by
    change (Int.castRingHom ℂ).mapMatrix S * (Int.castRingHom ℂ).mapMatrix S = 1
    rw [← map_mul, hS, map_one]
  have hconj : (fun i => conj ((complexMatrix S *ᵥ (fun j => conj (z j))) i)) =
      complexMatrix S *ᵥ z := by
    have hmatrix : (complexMatrix S).map (starRingEnd ℂ) = complexMatrix S := by
      ext i j
      change conj (S i j : ℂ) = (S i j : ℂ)
      simp
    have hvector : (starRingEnd ℂ) ∘ (fun j => conj (z j)) = z := by
      funext i
      simp
    funext i
    exact (RingHom.map_mulVec (starRingEnd ℂ) (complexMatrix S) (fun j => conj (z j)) i).trans
      (by rw [hmatrix, hvector])
  rw [complexTorusConjugation_apply, complexTorusConjugation_apply, hconj,
    Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec]

private theorem complexTorusConjugation_period (S : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ) :
    complexTorusConjugation S (complexTorusPeriod r a) = -complexTorusPeriod r (S *ᵥ a) := by
  funext i
  change (∑ j, (S i j : ℂ) * conj ((a j : ℂ) * (2 * Real.pi * Complex.I))) =
    -((↑(∑ j, S i j * a j) : ℂ) * (2 * Real.pi * Complex.I))
  push_cast
  rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [map_ofNat]
  ring

private theorem complexTorusExp_conjugation (S : Matrix (Fin r) (Fin r) ℤ) (z : Fin r → ℂ) :
    complexTorusExp r (Multiplicative.ofAdd (complexTorusConjugation S z)) =
      fun i => ∏ j, (Units.map Complex.conjAe.toAlgHom.toMonoidHom
        (complexTorusExp r (Multiplicative.ofAdd z) j)) ^ S i j := by
  funext i
  apply Units.ext
  change Complex.exp (∑ j, (S i j : ℂ) * conj (z j)) =
    ((∏ j, (Units.map Complex.conjAe.toAlgHom.toMonoidHom
        (complexTorusExp r (Multiplicative.ofAdd z) j)) ^ S i j : ℂˣ) : ℂ)
  rw [Complex.exp_sum, Units.coe_prod]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_int_mul, Complex.exp_conj]
  simp [complexTorusExp, complexUnitExp]

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v'} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup 𝔸 G) (R' : RealReductiveGroup 𝔸 H)
  (𝔥 : LieSubalgebra ℝ R.lieAlgebra) (α : 𝔥 →ₗ[ℝ] ℂ)

local notation "B" => ℂ ⊗[ℝ] 𝔸
private abbrev realInclusion : 𝔸 →ₐ[ℝ] B := Algebra.TensorProduct.includeRight

private abbrev conjugateUnits : Bˣ →* Bˣ :=
  Units.map (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ 𝔸)).toMonoidHom

/-- A cocharacter basis of the full complex Cartan centralizer yields the logarithmic
chart for the reflection obstruction. The cocycle is the specified coroot evaluated at `-1`. -/
theorem RealReductiveGroup.hasReflectionLatticeObstruction_of_torusCoordinates
    (L : Subgroup Bˣ) (n : Bˣ) (hnL : n ∈ L)
    (hL : ∀ h : H, Units.map realInclusion.toMonoidHom (R'.toUnits h) ∈ L)
    (hn : ∀ X : 𝔥, (n : B) * realInclusion ((X : R.lieAlgebra) : 𝔸) * (↑n⁻¹ : B) =
      realInclusion ((R.rootReflection 𝔥 α X : R.lieAlgebra) : 𝔸))
    (T : (Fin r → ℂˣ) →* Bˣ) (hT : Function.Injective T)
    (hcentralizer : ∀ t : Bˣ, t ∈ T.range ↔ t ∈ L ∧ ∀ X : 𝔥,
      (t : B) * realInclusion ((X : R.lieAlgebra) : 𝔸) =
        realInclusion ((X : R.lieAlgebra) : 𝔸) * (t : B))
    (S : Matrix (Fin r) (Fin r) ℤ) (hS : S * S = 1)
    (hconj : ∀ t : Fin r → ℂˣ, conjugateUnits (T t) =
      T (fun i => ∏ j, (Units.map Complex.conjAe.toAlgHom.toMonoidHom (t j)) ^ S i j))
    (a : Fin r → ℤ) (ha : S *ᵥ a = -a) (hnorm : ∀ k, a ≠ k - S *ᵥ k)
    (hcocycle : n⁻¹ * conjugateUnits n = T (fun i => (-1 : ℂˣ) ^ a i)) :
    R.HasReflectionLatticeObstruction R' 𝔥 α := by
  refine ⟨L, n, hnL, hL, hn, r, complexTorusPeriod r, T.comp (complexTorusExp r),
    complexTorusConjugation S, S.mulVecLin.toAddMonoidHom, a, complexTorusPeriod_injective r,
    complexTorusConjugation_involutive S hS, complexTorusConjugation_period S, ?_, ?_, ?_,
    ha, hnorm, ?_⟩
  · intro z
    simp only [MonoidHom.comp_apply]
    rw [hconj, complexTorusExp_conjugation]
  · intro z
    simp only [MonoidHom.comp_apply, ← map_one T, hT.eq_iff]
    exact complexTorusExp_eq_one_iff z
  · intro t
    rw [← hcentralizer]
    constructor
    · rintro ⟨x, rfl⟩
      obtain ⟨z, rfl⟩ := complexTorusExp_surjective r x
      exact ⟨z.toAdd, rfl⟩
    · rintro ⟨z, rfl⟩
      exact ⟨complexTorusExp r (Multiplicative.ofAdd z), rfl⟩
  · exact hcocycle.trans (congrArg T (complexTorusExp_half_period a)).symm

end Langlands.RealReductive
