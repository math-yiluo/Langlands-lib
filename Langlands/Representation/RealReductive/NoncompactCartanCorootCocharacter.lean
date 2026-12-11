import Langlands.Representation.RealReductive.NoncompactCartanRootCayley
import Langlands.Representation.RealReductive.LieAlgebraJordan
import Langlands.Representation.RealReductive.ReflectionTorusCoordinates
import Mathlib.LinearAlgebra.Eigenspace.Semisimple

/-! # Integrating the coroot of a noncompact imaginary root -/

set_option autoImplicit false

noncomputable section

open scoped TensorProduct Nat
open Langlands.LinearLieGroup NormedSpace

open private complexLieInclusion_lie instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instCompleteSpaceTensorProductRealComplex_langlands
  from Langlands.Representation.RealReductive.InnerTypeConnectedProof

open private complexUnitExp from Langlands.Representation.RealReductive.ReflectionTorusCoordinates

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem eigenvalue_is_integer_of_sl2 {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {H E F : Module.End ℂ V} (ht : IsSl2Triple H E F)
    {a : ℂ} {v : V} (hv : H.HasEigenvector a v) :
    ∃ k : ℤ, a = k := by
  let w (n : ℕ) := (E ^ n) v
  let μ (n : ℕ) : ℂ := a + 2 * n
  have hw (n : ℕ) : H (w n) = μ n • w n :=
    ht.lie_h_pow_toEnd_e hv.apply_eq_smul n
  have hnil : ∃ n, w n = 0 := by
    by_contra! hne
    have hμ : Function.Injective μ := by
      intro n m he
      have hnm : (n : ℂ) = (m : ℂ) := by
        dsimp only [μ] at he
        linear_combination he / 2
      exact Nat.cast_injective hnm
    have hEig (z : Set.range μ) : H.HasEigenvector z (w z.property.choose) := by
      refine ⟨?_, hne z.property.choose⟩
      rw [Module.End.mem_eigenspace_iff]
      exact (hw z.property.choose).trans
        (congrArg (· • w z.property.choose) z.property.choose_spec)
    have _i := (H.eigenvectors_linearIndependent (Set.range μ) _ hEig).finite
    exact (Set.infinite_range_of_injective hμ) (Set.toFinite _)
  have hv0 : w 0 ≠ 0 := by simpa [w] using hv.2
  obtain ⟨n, hn, hn'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hv0 hnil
  have hprim : ht.HasPrimitiveVectorWith (w n) (μ n) := by
    refine ⟨hn, hw n, ?_⟩
    change E ((E ^ n) v) = 0
    simpa only [w, pow_succ', Module.End.mul_apply] using hn'
  obtain ⟨m, hm⟩ := hprim.exists_nat
  refine ⟨(m : ℤ) - 2 * (n : ℤ), ?_⟩
  push_cast
  dsimp only [μ] at hm
  linear_combination hm

private theorem complex_exp_mul_of_mul_eq_smul {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [FiniteDimensional ℂ B] [CompleteSpace B] {X v : B} {a : ℂ} (hv : X * v = a • v) :
    NormedSpace.exp X * v = Complex.exp a • v := by
  let ev : B →ₗ[ℂ] B :=
    (LinearMap.applyₗ (R := ℂ) (M := B) (M₂ := B) v).comp (Algebra.lmul ℂ B).toLinearMap
  have hev (Y : B) : ev Y = Y * v := rfl
  have hpow (n : ℕ) : X ^ n * v = a ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, mul_assoc, hv, Algebra.mul_smul_comm, ih, smul_smul, mul_comm a, ← pow_succ]
  have hterm (n : ℕ) :
      ev ((n !⁻¹ : ℂ) • X ^ n) = ((n !⁻¹ : ℂ) • a ^ n) • v := by
    rw [map_smul, hev, hpow, smul_smul, smul_eq_mul]
  have hm := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X).map
    ev.toAddMonoidHom ev.continuous_of_finiteDimensional
  change HasSum (fun n : ℕ => ev ((n !⁻¹ : ℂ) • X ^ n)) (ev (NormedSpace.exp X)) at hm
  simp only [hterm] at hm
  have hs := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) a).smul_const v
  simpa only [hev, ← Complex.exp_eq_exp_ℂ] using hm.unique hs

namespace RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra} {α : h →ₗ[ℝ] ℂ}
  {T : h} {U V : R.lieAlgebra}

local notation "B" => ℂ ⊗[ℝ] A
local notation "j" => (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] B)

attribute [local instance] instNormedRingTensorProductRealComplex_langlands
  instNormedAlgebraComplexTensorProductReal_langlands
  instCompleteSpaceTensorProductRealComplex_langlands

/-- The diagonal member of the complex `sl₂` triple of a normalized noncompact
imaginary root plane. -/
def noncompactCorootVector (T : h) : R.complexLieAlgebra :=
  ((-2 : ℂ) * Complex.I) ⊗ₜ[ℝ] (T : R.lieAlgebra)

private theorem isSemisimple_lmul_complexCartan (hh : R.IsCartanSubalgebra h) (T : h) :
    (Algebra.lmul ℂ B (j ((T : R.lieAlgebra) : A))).IsSemisimple := by
  let D := Algebra.lmul ℝ A ((T : R.lieAlgebra) : A)
  let p := minpoly ℝ D
  have hs : D.IsSemisimple := R.isSemisimple_lmul_of_mem_cartan hh T.property
  have hp := PerfectField.separable_iff_squarefree.mpr hs.minpoly_squarefree
  have hT : Polynomial.aeval ((T : R.lieAlgebra) : A) p = 0 := by
    apply Algebra.lmul_injective (R := ℝ)
    rw [← Polynomial.aeval_algHom_apply, map_zero]
    exact minpoly.aeval ℝ D
  have hj :
      Polynomial.aeval (j ((T : R.lieAlgebra) : A)) (p.map (algebraMap ℝ ℂ)) = 0 := by
    rw [← Polynomial.aeval_eq_aeval_map (IsScalarTower.algebraMap_eq ℝ ℂ B).symm,
      Polynomial.aeval_algHom_apply j, hT, map_zero]
  apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hp.map (f := algebraMap ℝ ℂ)).squarefree
  rw [Polynomial.aeval_algHom_apply, hj, map_zero]

/-- The diagonal member of an `sl₂` triple on a complexified real Cartan line
has period `2πi` in the ambient group exponential. -/
theorem complexExp_sl2_period_of_cartan (hh : R.IsCartanSubalgebra h) (T : h)
    {z : ℂ} {H E F : R.complexLieAlgebra} (ht : IsSl2Triple H E F)
    (hH : H = z • ((1 : ℂ) ⊗ₜ[ℝ] (T : R.lieAlgebra))) :
    R.complexExp ((2 * Real.pi * Complex.I : ℂ) • H) = 1 := by
  let l : R.complexLieAlgebra →ₗ[ℂ] Module.End ℂ B :=
    (Algebra.lmul ℂ B).toLinearMap.comp R.complexLieToAmbient
  have hl (X Y : R.complexLieAlgebra) : l ⁅X, Y⁆ = ⁅l X, l Y⁆ := by
    change Algebra.lmul ℂ B (R.complexLieToAmbient ⁅X, Y⁆) = _
    rw [complexLieToAmbient, complexLieInclusion_lie, map_sub, map_mul, map_mul,
      LieRing.of_associative_ring_bracket]
    rfl
  have hinj : Function.Injective l :=
    Algebra.lmul_injective.comp R.complexLieToAmbient_injective
  have ht' : IsSl2Triple (l H) (l E) (l F) :=
    ⟨fun hz => ht.h_ne_zero (hinj (hz.trans (map_zero l).symm)),
      by rw [← hl, ht.lie_e_f],
      by rw [← hl, ht.lie_h_e_nsmul, map_nsmul],
      by rw [← hl, ht.lie_h_f_nsmul, map_neg, map_nsmul]⟩
  have hlH : l H = z • Algebra.lmul ℂ B (j ((T : R.lieAlgebra) : A)) := by
    rw [hH, map_smul]
    dsimp only [l, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
    rw [complexLieToAmbient_tmul, Algebra.TensorProduct.includeRight_apply]
  have hs : (l H).IsSemisimple := by
    rw [hlH]
    exact Module.End.IsSemisimple_smul _ (R.isSemisimple_lmul_complexCartan hh T)
  let c : ℂ := 2 * Real.pi * Complex.I
  let X := R.complexLieToAmbient (c • H)
  let D := Algebra.lmul ℂ B (NormedSpace.exp X) - LinearMap.id
  have hker : ⨆ a, (l H).eigenspace a ≤ LinearMap.ker D := by
    refine iSup_le fun a w hw => ?_
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
    change NormedSpace.exp X * w = w
    by_cases hw0 : w = 0
    · simp [hw0]
    have hw' : (l H).HasEigenvector a w := ⟨hw, hw0⟩
    obtain ⟨k, rfl⟩ := eigenvalue_is_integer_of_sl2 ht' hw'
    have hmul : X * w = ((k : ℂ) * c) • w := by
      dsimp only [X]
      rw [map_smul, Algebra.smul_mul_assoc, show R.complexLieToAmbient H * w = _ from
        hw'.apply_eq_smul, smul_smul, mul_comm]
    rw [complex_exp_mul_of_mul_eq_smul hmul, Complex.exp_int_mul_two_pi_mul_I, one_smul]
  have he : (1 : B) ∈ LinearMap.ker D := hker (by rw [hs.iSup_eigenspace_eq_top]; trivial)
  apply Units.ext
  change NormedSpace.exp X = 1
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at he
  change NormedSpace.exp X * (1 : B) = 1 at he
  simpa only [mul_one] using he

/-- The diagonal member of the normalized root triple has period `2πi` in the
ambient group exponential. -/
theorem noncompactCorootVector_exp_period (hh : R.IsCartanSubalgebra h)
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    R.complexExp ((2 * Real.pi * Complex.I : ℂ) • R.noncompactCorootVector T) = 1 := by
  refine R.complexExp_sl2_period_of_cartan hh T (z := -2 * Complex.I)
    (R.normalizedNoncompactCartanRootPlane_sl2 hUV hT hBracket).1 ?_
  rw [noncompactCorootVector, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

private def complexLineExp (H : R.complexLieAlgebra) : Multiplicative ℂ →* Bˣ where
  toFun z := R.complexExp (z.toAdd • H)
  map_one' := by
    change R.complexExp ((0 : ℂ) • H) = 1
    apply Units.ext
    simp [complexExp, coe_expUnit]
  map_mul' z z' := by
    change R.complexExp ((z.toAdd + z'.toAdd) • H) = _
    rw [add_smul]
    apply R.complexExp_add_of_lie_eq_zero
    rw [smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

private theorem complexUnitExp_log :
    Function.RightInverse (fun t : ℂˣ => Multiplicative.ofAdd (Complex.log (t : ℂ)))
      complexUnitExp := by
  intro t
  apply Units.ext
  exact Complex.exp_log t.ne_zero

private theorem noncompactCorootVector_exp_ker (hh : R.IsCartanSubalgebra h)
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    complexUnitExp.ker ≤ (R.complexLineExp (R.noncompactCorootVector T)).ker := by
  intro z hz
  change complexUnitExp z = 1 at hz
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (congrArg Units.val hz)
  have hz' : z = Multiplicative.ofAdd (2 * Real.pi * Complex.I : ℂ) ^ k := by
    apply Multiplicative.toAdd.injective
    change z.toAdd = k • (2 * Real.pi * Complex.I : ℂ)
    simpa only [zsmul_eq_mul] using hk
  rw [MonoidHom.mem_ker, hz', map_zpow]
  change R.complexExp ((2 * Real.pi * Complex.I : ℂ) • R.noncompactCorootVector T) ^ k = 1
  rw [R.noncompactCorootVector_exp_period hh hUV hT hBracket, one_zpow]

/-- The coroot homomorphism obtained by descending the exponential of the
diagonal element of the normalized root triple. -/
def noncompactCorootCocharacter (hh : R.IsCartanSubalgebra h)
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    ℂˣ →* Bˣ :=
  complexUnitExp.liftOfRightInverse _ complexUnitExp_log
    ⟨R.complexLineExp (R.noncompactCorootVector T), R.noncompactCorootVector_exp_ker hh hUV hT hBracket⟩

/-- Evaluation of the coroot on a scalar exponential. -/
theorem noncompactCorootCocharacter_exp (hh : R.IsCartanSubalgebra h)
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) (z : ℂ) :
    R.noncompactCorootCocharacter hh hUV hT hBracket
        (Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z)) =
      R.complexExp (z • R.noncompactCorootVector T) :=
  complexUnitExp.liftOfRightInverse_comp_apply _ complexUnitExp_log
    ⟨R.complexLineExp (R.noncompactCorootVector T), R.noncompactCorootVector_exp_ker hh hUV hT hBracket⟩
    (Multiplicative.ofAdd z)

/-- The values of the coroot homomorphism belong to the complex hull. -/
theorem noncompactCorootCocharacter_mem_complexHull (hh : R.IsCartanSubalgebra h)
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) (t : ℂˣ) :
    R.noncompactCorootCocharacter hh hUV hT hBracket t ∈ R.complexHull := by
  obtain ⟨z, rfl⟩ := complexUnitExp_log.surjective t
  change R.noncompactCorootCocharacter hh hUV hT hBracket
    (Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero _)) ∈ R.complexHull
  rw [R.noncompactCorootCocharacter_exp]
  exact R.complexExp_mem_complexHull _

/-- At `-1`, the coroot is the exponential of `2π T`. -/
theorem noncompactCorootCocharacter_neg_one (hh : R.IsCartanSubalgebra h)
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    R.noncompactCorootCocharacter hh hUV hT hBracket (-1) =
      R.complexExp ((2 * Real.pi : ℂ) ⊗ₜ[ℝ] (T : R.lieAlgebra)) := by
  have h := R.noncompactCorootCocharacter_exp hh hUV hT hBracket (Real.pi * Complex.I)
  rw [show Units.mk0 (Complex.exp (Real.pi * Complex.I)) (Complex.exp_ne_zero _) =
    (-1 : ℂˣ) from Units.ext Complex.exp_pi_mul_I] at h
  rw [h, noncompactCorootVector, TensorProduct.smul_tmul', smul_eq_mul,
    show (Real.pi : ℂ) * Complex.I * (-2 * Complex.I) = 2 * Real.pi by
      linear_combination (-2 * Real.pi : ℂ) * Complex.I_mul_I]

/-- The right conjugation cocycle of the half-turn is the coroot at `-1`. -/
theorem normalizedNoncompactCartanRootPlane_cocycle_eq_coroot_neg_one
    (hh : R.IsCartanSubalgebra h) (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) :
    conjugationCocycle
      (Units.map
        (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)).toMonoidHom)
      (R.noncompactRootRotation U Real.pi) =
    R.noncompactCorootCocharacter hh hUV hT hBracket (-1) :=
  (R.normalizedNoncompactCartanRootPlane_conjugationCocycle hUV hT hBracket).trans
    (R.noncompactCorootCocharacter_neg_one hh hUV hT hBracket).symm

/-- Conjugation of the coroot inverts it after conjugating its scalar argument. -/
theorem noncompactCorootCocharacter_conj (hh : R.IsCartanSubalgebra h)
    (hUV : R.IsNoncompactCartanRootPlane α U V)
    (hT : (α T).im = 1) (hBracket : ⁅U, V⁆ = (T : R.lieAlgebra)) (t : ℂˣ) :
    Units.map (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)).toMonoidHom
        (R.noncompactCorootCocharacter hh hUV hT hBracket t) =
      (R.noncompactCorootCocharacter hh hUV hT hBracket
        (Units.map Complex.conjAe.toAlgHom.toMonoidHom t))⁻¹ := by
  obtain ⟨z, rfl⟩ := complexUnitExp_log.surjective t
  change _ =
    (R.noncompactCorootCocharacter hh hUV hT hBracket
      (Units.map Complex.conjAe.toAlgHom.toMonoidHom
        (Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero _))))⁻¹
  rw [show Units.map Complex.conjAe.toAlgHom.toMonoidHom
      (Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero _)) =
        Units.mk0 (Complex.exp (starRingEnd ℂ z.toAdd)) (Complex.exp_ne_zero _) from
      Units.ext (Complex.exp_conj (x := z.toAdd)).symm]
  change Units.map
    (Algebra.TensorProduct.map Complex.conjAe.toAlgHom (AlgHom.id ℝ A)).toMonoidHom
      (R.noncompactCorootCocharacter hh hUV hT hBracket
        (Units.mk0 (Complex.exp z.toAdd) (Complex.exp_ne_zero _))) = _
  rw [R.noncompactCorootCocharacter_exp, R.noncompactCorootCocharacter_exp,
    ← R.complexExp_neg]
  simp only [noncompactCorootVector, TensorProduct.smul_tmul', smul_eq_mul,
    ← TensorProduct.neg_tmul, R.complexExp_conj_tmul, map_mul, map_ofNat, map_neg,
    Complex.conj_I, mul_neg, neg_mul, neg_neg]

end RealReductiveGroup
end Langlands.RealReductive
