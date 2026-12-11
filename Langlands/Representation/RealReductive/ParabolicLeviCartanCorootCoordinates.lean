import Langlands.Representation.RealReductive.ParabolicLeviCartanConjugation
import Langlands.Representation.RealReductive.NoncompactCartanReflectionLattice

/-!
# Coordinates of noncompact imaginary coroots in the complex Levi Cartan centralizer
-/

noncomputable section

open scoped TensorProduct Matrix.Norms.Operator
open Langlands.LinearLieGroup Multiplicative NormedSpace

open private instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instNormedAlgebraRealTensorProductComplex_langlands
  instCompleteSpaceTensorProductRealComplex_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

namespace Langlands.RealReductive.ParabolicPair

open private complexLeviCartanGenerators
  from Langlands.Representation.RealReductive.ParabolicLeviCartanLie
open private exists_complexLeviCartanBasis
  from Langlands.Representation.RealReductive.ParabolicLeviCartanDiagonal

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)

local notation "B" => ℂ ⊗[ℝ] A
local notation "M₀" => P.zeroLevi.identityComponent
local notation "ι" => Fin (Module.finrank ℂ B)

attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instNormedAlgebraRealTensorProductComplex_langlands
  instCompleteSpaceTensorProductRealComplex_langlands

private local instance : NormedAlgebra ℚ B := NormedAlgebra.restrictScalars ℚ ℝ B

private theorem corootVector_mem_complexLeviCartanDirections
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} (T : h) :
    (M₀).complexLieToAmbient ((M₀).noncompactCorootVector T) ∈
      P.complexLeviCartanDirections h := by
  have hT : P.complexLeviCartanInclusion h T ∈ P.complexLeviCartanDirections h :=
    Submodule.subset_span (Or.inr ⟨T, rfl⟩)
  convert (P.complexLeviCartanDirections h).smul_mem ((-2 : ℂ) * Complex.I) hT using 1
  rw [RealReductiveGroup.noncompactCorootVector, RealReductiveGroup.complexLieToAmbient_tmul]
  change _ = _ • ((1 : ℂ) ⊗ₜ[ℝ] ((T : (M₀).lieAlgebra) : A))
  rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]

/-- The coroot of a normalized noncompact imaginary root plane takes values in the
complex Levi Cartan centralizer. -/
def noncompactCorootInComplexLeviCartan
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} {α : h →ₗ[ℝ] ℂ}
    {T : h} {U V : (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hCartan : (M₀).IsCompactCartan h)
    (hUV : (M₀).IsNoncompactCartanRootPlane α U V) (hT : (α T).im = 1)
    (hBracket : ⁅U, V⁆ = (T : (M₀).lieAlgebra)) :
    ℂˣ →* P.complexLeviCartanCentralizer h :=
  ((M₀).noncompactCorootCocharacter hCartan.1 hUV hT hBracket).codRestrict _ (fun x => by
    let z := Complex.log (x : ℂ)
    have hx : Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z) = x :=
      Units.ext (Complex.exp_log x.ne_zero)
    rw [← hx, (M₀).noncompactCorootCocharacter_exp]
    change expUnit B ((M₀).complexLieToAmbient (z • (M₀).noncompactCorootVector T)) ∈ _
    rw [map_smul]
    simpa only [one_smul] using (P.mem_complexLeviCartanDirections_iff hR hCartan).1
      ((P.complexLeviCartanDirections h).smul_mem z
        (P.corootVector_mem_complexLeviCartanDirections T)) (1 : ℝ))

set_option maxHeartbeats 800000 in
private theorem exists_diagonal_coroot_exponents
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} {α : h →ₗ[ℝ] ℂ}
    {T : h} {U V : (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hCartan : (M₀).IsCompactCartan h)
    (hUV : (M₀).IsNoncompactCartanRootPlane α U V) (hT : (α T).im = 1)
    (hBracket : ⁅U, V⁆ = (T : (M₀).lieAlgebra)) :
    ∃ n : ι → ℤ, ∀ x : ℂˣ, ∀ i : ι,
      P.complexLeviCartanDiagonalHom hR hCartan
        (P.noncompactCorootInComplexLeviCartan hR hCartan hUV hT hBracket x) i = x ^ n i := by
  let b := P.complexLeviCartanBasis hCartan
  let f := Algebra.leftMulMatrix b
  let K := (M₀).complexLieToAmbient ((M₀).noncompactCorootVector T)
  have hK : K ∈ P.complexLeviCartanDirections h :=
    P.corootVector_mem_complexLeviCartanDirections T
  choose w hw using (exists_complexLeviCartanBasis P hCartan).choose_spec K hK
  have hd : f K = Matrix.diagonal w := by
    ext i j
    rw [Algebra.leftMulMatrix_eq_repr_mul]
    change b.repr (K * b j) i = _
    rw [show K * b j = w j • b j from hw j, map_smul, Finsupp.smul_apply, b.repr_self, smul_eq_mul]
    by_cases h : i = j
    · subst j
      simp
    · simp [h]
  have hf : Continuous f := f.toLinearMap.continuous_of_finiteDimensional
  have hexp (z : ℂ) : f (((M₀).complexExp (z • (M₀).noncompactCorootVector T)) : B) =
      Matrix.diagonal (fun i => Complex.exp (z * w i)) := by
    change f (exp ((M₀).complexLieToAmbient (z • (M₀).noncompactCorootVector T))) = _
    rw [map_smul]
    change f (exp (z • K)) = _
    rw [map_exp f hf, map_smul, hd, ← Matrix.diagonal_smul]
    calc
      _ = Matrix.diagonal (exp (z • w)) := Matrix.exp_diagonal _
      _ = _ := by
        congr 1
        funext i
        rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ]
        rfl
  let p : ℂ := 2 * Real.pi * Complex.I
  have hp : p ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
  have hm := hexp p
  rw [(M₀).noncompactCorootVector_exp_period hCartan.1 hUV hT hBracket] at hm
  change f 1 = _ at hm
  rw [map_one] at hm
  have hn (i : ι) : ∃ n : ℤ, w i = n := by
    have hi := congrArg (fun m : Matrix ι ι ℂ => m i i) hm
    simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq] at hi
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hi.symm
    exact ⟨n, mul_right_cancel₀ hp (by simpa only [mul_comm (w i) p] using hn)⟩
  choose n hn using hn
  refine ⟨n, fun x i => Units.ext ?_⟩
  let z := Complex.log (x : ℂ)
  have hx : Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z) = x :=
    Units.ext (Complex.exp_log x.ne_zero)
  change f ((((M₀).noncompactCorootCocharacter hCartan.1 hUV hT hBracket x : Bˣ)) : B) i i =
    ((x ^ n i : ℂˣ) : ℂ)
  rw [← hx, (M₀).noncompactCorootCocharacter_exp, hexp, Matrix.diagonal_apply_eq, hn i,
    mul_comm z, Complex.exp_int_mul, Units.val_zpow_eq_zpow_val]
  rfl

local notation "σ" => Units.map (RingHom.toMonoidHom
  (AlgHom.toRingHom (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A))))
local notation "bar" => Units.map Complex.conjAe.toAlgHom.toMonoidHom

set_option maxHeartbeats 800000 in
/-- The monomial coordinates of the Cartan centralizer express both coefficient conjugation
and the noncompact coroot by integral exponents. -/
theorem exists_complexLeviCartanCorootCoordinates
    {h : LieSubalgebra ℝ (M₀).lieAlgebra} {α : h →ₗ[ℝ] ℂ}
    {T : h} {U V : (M₀).lieAlgebra}
    (hR : R.IsConnectedRealPoints) (hCartan : (M₀).IsCompactCartan h)
    (hUV : (M₀).IsNoncompactCartanRootPlane α U V) (hT : (α T).im = 1)
    (hBracket : ⁅U, V⁆ = (T : (M₀).lieAlgebra)) :
    ∃ (r : ℕ) (C : (Fin r → ℂˣ) →* Bˣ), Function.Injective C ∧
      C.range = P.complexLeviCartanCentralizer h ∧
      ∃ (S : Matrix (Fin r) (Fin r) ℤ) (a : Fin r → ℤ), S * S = 1 ∧
        (∀ t : Fin r → ℂˣ, σ (C t) = C (fun i => ∏ k, bar (t k) ^ S i k)) ∧
        ∀ x : ℂˣ, (M₀).noncompactCorootCocharacter hCartan.1 hUV hT hBracket x =
          C (fun i => x ^ a i) := by
  obtain ⟨r, C, lift, weights, hlift, hweights⟩ := P.exists_complexLeviCartanCoordinates hR hCartan
  obtain ⟨S, hS, hσ⟩ := P.exists_complexLeviCartanConjugation hR hCartan C lift weights hlift hweights
  obtain ⟨n, hn⟩ := P.exists_diagonal_coroot_exponents hR hCartan hUV hT hBracket
  let F := (P.complexLeviCartanCentralizer h).subtype.comp C.toMonoidHom
  let a (i : Fin r) : ℤ := ∑ k, n k * lift i k
  refine ⟨r, F, Subtype.val_injective.comp C.injective, ?_, S, a, hS, hσ, fun x => ?_⟩
  · ext t
    exact ⟨fun ⟨z, hz⟩ => hz ▸ (C z).property,
      fun ht => ⟨C.symm ⟨t, ht⟩, congrArg Subtype.val (C.apply_symm_apply ⟨t, ht⟩)⟩⟩
  let χ := P.noncompactCorootInComplexLeviCartan hR hCartan hUV hT hBracket
  have he : χ x = C (fun i => x ^ a i) := by
    apply C.symm.injective
    rw [C.symm_apply_apply]
    funext i
    rw [← hlift (C.symm (χ x)) i, C.apply_symm_apply]
    rw [funext (hn x)]
    change (∏ k, (x ^ n k) ^ lift i k) = x ^ a i
    simp only [← zpow_mul]
    change (∏ k, zpowersHom ℂˣ x (ofAdd (n k * lift i k))) =
      zpowersHom ℂˣ x (ofAdd (∑ k, n k * lift i k))
    rw [ofAdd_sum, map_prod]
  exact congrArg Subtype.val he

end Langlands.RealReductive.ParabolicPair
