import Langlands.Endoscopy.LieGlobal.TensorFourier
import Langlands.Endoscopy.LieGlobal.GramFourierProof
import Langlands.Global.RankinSelberg.ArchimedeanExactFourierProducts
import Langlands.Global.RankinSelberg.ArchimedeanDeterminantProducts
import Langlands.Global.RankinSelberg.UnfoldingGL
import Langlands.Global.Factors.CuspidalPairPoleAdditiveInputs
import Langlands.Global.AdeleQuotientCompactProof

/-! # The local factors of the Lie Fourier transform -/

noncomputable section
open scoped Classical CategoryTheory.MonObj Matrix

namespace Langlands.Endoscopy.LieGlobal

open Global Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualSchwartzTensor
open Global.HeckeFunctionalEquation Global.CompletionPadic

universe u

namespace TensorFourier

variable {k : Type u} [Field k] [NumberField k] {n : ℕ} (B : RationalGL k n)

private theorem adelic_gram :
    GeneralLinearGroupPoints.adelicEquiv k n (gramPoint B) = AdelicGL.rational k n B := by
  rw [gramPoint, GeneralLinearGroupPoints.adelicEquiv_rational,
    (GeneralLinearGroupPoints.rationalEquiv k n).apply_symm_apply]

private theorem project_row {R F : Type*} [CommRing R] [CommRing F] (p : R →+* F)
    (x : Matrix (Fin 1) (Fin n) R) (A : Matrix (Fin n) (Fin n) R) :
    (fun j => p ((x * A) 0 j)) = (fun j => p (x 0 j)) ᵥ* A.map p := by
  funext j
  simp only [Matrix.mul_apply, Matrix.vecMul, dotProduct, map_sum, map_mul, Matrix.map_apply]

private theorem real_row (v : {v : InfinitePlace k // v.IsReal}) (x : RowVector k n) :
    realRowCoordinates k n v (x * (AdelicGL.rational k n B).val) =
      realRowCoordinates k n v x ᵥ* (realComponent k n v (gramPoint B)).val := by
  rw [← adelic_gram B]
  let p : Adeles k →+* ℝ :=
    (((Pi.evalRingHom (fun _ : {v : InfinitePlace k // v.IsReal} => ℝ) v).comp
      (RingHom.fst _ _)).comp (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace k).toRingHom).comp
        (RingHom.fst _ _)
  exact project_row p x (GeneralLinearGroupPoints.adelicEquiv k n (gramPoint B)).val

private theorem complex_row (v : {v : InfinitePlace k // v.IsComplex}) (x : RowVector k n) :
    complexRowCoordinates k n v (x * (AdelicGL.rational k n B).val) =
      complexRowCoordinates k n v x ᵥ* (complexComponent k n v (gramPoint B)).val := by
  rw [← adelic_gram B]
  let p : Adeles k →+* ℂ :=
    (((Pi.evalRingHom (fun _ : {v : InfinitePlace k // v.IsComplex} => ℂ) v).comp
      (RingHom.snd _ _)).comp (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace k).toRingHom).comp
        (RingHom.fst _ _)
  exact project_row p x (GeneralLinearGroupPoints.adelicEquiv k n (gramPoint B)).val

private theorem finite_row (v : FinitePlace k) (x : RowVector k n) :
    localCoordinates k n v (x * (AdelicGL.rational k n B).val) =
      localCoordinates k n v x ᵥ* (finiteComponent k n v (gramPoint B)).val := by
  rw [← adelic_gram B]
  exact project_row (finiteProjection k v) x (GeneralLinearGroupPoints.adelicEquiv k n (gramPoint B)).val

private theorem integral_row (v : FinitePlace k) (A : FiniteLocalGL k n v)
    (h : A ∈ FiniteAdelicGL.localIntegral k n v) (x : Fin n → FiniteCompletion k v) :
    (∀ j, (x ᵥ* A.val) j ∈ v.adicCompletionIntegers k) ↔
      ∀ j, x j ∈ v.adicCompletionIntegers k := by
  have hm (M : Matrix (Fin n) (Fin n) (FiniteCompletion k v))
      (hM : ∀ i j, M i j ∈ v.adicCompletionIntegers k) (y : Fin n → FiniteCompletion k v)
      (hy : ∀ j, y j ∈ v.adicCompletionIntegers k) (j : Fin n) :
      (y ᵥ* M) j ∈ v.adicCompletionIntegers k :=
    Subring.sum_mem _ fun i _ => Subring.mul_mem _ (hy i) (hM i j)
  obtain ⟨ha,hb⟩ := (FiniteAdelicGL.mem_localIntegral k n v A).mp h
  refine ⟨fun hx => ?_, hm A.val ha x⟩
  have hy := hm (A⁻¹).val hb _ hx
  rw [Matrix.vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.vecMul_one] at hy
  exact hy

private theorem integral_iff (S : Finset (FinitePlace k))
    (hS : ∀ v ∉ S, finiteComponent k n v (gramPoint B) ∈ FiniteAdelicGL.localIntegral k n v)
    (x : RowVector k n) :
    x * (AdelicGL.rational k n B).val ∈ integralOutside k n S ↔ x ∈ integralOutside k n S := by
  simp only [integralOutside, Set.mem_ofPred_eq, finite_row]
  exact forall_congr' fun v => forall_congr' fun hv => integral_row v _ (hS v hv) _

private theorem finite_transform (hs : B.valᵀ = B.val) (v : FinitePlace k)
    (ν : Correspondence.LocalAdditiveHaarMeasure (padicField v))
    (hν : Correspondence.IsSelfDualMeasure _ (standardFiniteAdditiveComponent k v) ν)
    (f : (Fin n → FiniteCompletion k v) → ℂ) (x : Fin n → FiniteCompletion k v) :
    finiteGramTransform B v f x =
      (Real.sqrt ((padicField v).canonicalTopologicalData.normalizedAbs
        (finiteComponent k n v (gramPoint B)).val.det) : ℂ) *
      padicRowFourier (padicField v) (standardFiniteAdditiveComponent k v) ν n f
        (x ᵥ* (finiteComponent k n v (gramPoint B)).val) := by
  have hsymm : (finiteComponent k n v (gramPoint B)).valᵀ =
      (finiteComponent k n v (gramPoint B)).val := by
    rw [finiteComponent, adelic_gram]
    apply Matrix.ext
    intro i j
    exact congrArg ((finiteProjection k v).comp (diagonal k)) (congrFun (congrFun hs i) j)
  exact (padicGramFourier (padicField v) (padicField v).canonicalTopologicalData
    (standardFiniteAdditiveComponent k v) ν hν (finiteComponent k n v (gramPoint B)) hsymm).2 f x

private theorem sqrt_product {I J L : Type*} [Fintype I] [Fintype J] [Fintype L]
    (a : I → ℝ) (b : J → ℝ) (c : L → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ j, 0 ≤ b j) (hc : ∀ l, 0 ≤ c l)
    (h : (∏ i, a i) * (∏ j, b j) * (∏ l, c l) = 1) :
    (∏ i, (Real.sqrt (a i) : ℂ)) * (∏ j, (Real.sqrt (b j) : ℂ)) *
      (∏ l, (Real.sqrt (c l) : ℂ)) = 1 := by
  have ha' := Finset.prod_nonneg (s := Finset.univ) (fun i _ => ha i)
  have hb' := Finset.prod_nonneg (s := Finset.univ) (fun j _ => hb j)
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_prod,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.sqrt_prod _ (fun i _ => ha i),
    ← Real.sqrt_prod _ (fun j _ => hb j), ← Real.sqrt_prod _ (fun l _ => hc l),
    ← Real.sqrt_mul ha', ← Real.sqrt_mul (mul_nonneg ha' hb'), h, Real.sqrt_one,
    Complex.ofReal_one]

private theorem determinant_product (S : Finset (FinitePlace k))
    (hS : ∀ v ∉ S, finiteComponent k n v (gramPoint B) ∈ FiniteAdelicGL.localIntegral k n v) :
    (∏ v, (Real.sqrt (ArchimedeanLocal.realNormalizedAbs
      (realComponent k n v (gramPoint B)).val.det) : ℂ)) *
    (∏ w, (Real.sqrt (ArchimedeanLocal.complexNormalizedAbs
      (complexComponent k n w (gramPoint B)).val.det) : ℂ)) *
    (∏ v : S, (Real.sqrt ((padicField v.1).canonicalTopologicalData.normalizedAbs
      (finiteComponent k n v.1 (gramPoint B)).val.det) : ℂ)) = 1 := by
  have hg : gramPoint B ∈ unipotentIntegralOutside k n S := by
    intro v hv
    refine ⟨(finiteComponent k n v (gramPoint B))⁻¹, inv_mem (hS v hv),
      fun i => ?_, fun i j hij => ?_⟩
    · simp
    · simp [Matrix.one_apply_ne hij.ne']
  refine sqrt_product (fun v => ArchimedeanLocal.realNormalizedAbs
      (realComponent k n v (gramPoint B)).val.det)
    (fun w => ArchimedeanLocal.complexNormalizedAbs (complexComponent k n w (gramPoint B)).val.det)
    (fun v : S => (padicField v.1).canonicalTopologicalData.normalizedAbs
      (finiteComponent k n v.1 (gramPoint B)).val.det)
    (fun _ => abs_nonneg _) (fun _ => sq_nonneg _) (fun _ => ?_) ?_
  · exact PadicField.TopologicalData.normalizedAbs_nonneg _ _
  · exact (DeterminantProducts.detNorm_product k n S (gramPoint B) hg).symm.trans
      (Unfolding.detNorm_rational k n ((GeneralLinearGroupPoints.rationalEquiv k n).symm B))

private theorem cancel_factors {a b c : ℂ} (ha : a * b * c = 1) (x y z : ℂ) :
    x * y * z = (a * x) * (b * y) * (c * z) := by
  calc
    _ = (a * b * c) * (x * y * z) := by rw [ha, one_mul]
    _ = _ := by ac_rfl

private theorem row_transform (hs : B.valᵀ = B.val) (S : Finset (FinitePlace k))
    (hS : ∀ v ∉ S, finiteComponent k n v (gramPoint B) ∈ FiniteAdelicGL.localIntegral k n v)
    (hψ : standardGlobalAdditiveSupport k ⊆ S)
    (ΦR : {v : InfinitePlace k // v.IsReal} → SchwartzMap (Fin n → ℝ) ℂ)
    (ΦC : {v : InfinitePlace k // v.IsComplex} → SchwartzMap (Fin n → ℂ) ℂ)
    (Φv : (v : FinitePlace k) → (Fin n → FiniteCompletion k v) → ℂ)
    (x : RowVector k n) :
    fourierTransform k n (standardGlobalAdditiveCharacter k).complex
      (restrictedTensor k n S ΦR ΦC Φv) (x * (AdelicGL.rational k n B).val) =
    (integralOutside k n S).indicator (fun y =>
      (∏ v, realGramTransform B v (ΦR v) (realRowCoordinates k n v y)) *
      (∏ w, complexGramTransform B w (ΦC w) (complexRowCoordinates k n w y)) *
      ∏ v : S, finiteGramTransform B v.1 (Φv v.1) (localCoordinates k n v.1 y)) x := by
  let : CompactSpace (AdeleQuotient k) := compactSpace_adeleQuotient k
  choose ν hν using fun v => (existsUnique_selfDualMeasure_standardFiniteAdditiveComponent k v).exists
  rw [restrictedTensorFourier k (standardGlobalAdditiveCharacter k)
    (standardGlobalAdditiveCharacter_diagonal k) S (standardGlobalAdditiveSupport_spec k hψ)
    (fun _ => 1) (fun v => standardGlobalAdditiveCharacter_isRealComponent k v.1 v.2)
    (fun _ => 1) (fun w => standardGlobalAdditiveCharacter_isComplexComponent k w.1 w.2)
    (standardFiniteAdditiveComponent k)
    (isCanonicalFiniteAdditiveComponent_standardFiniteAdditiveComponent k) ν hν n ΦR ΦC Φv]
  by_cases hx : x ∈ integralOutside k n S
  · rw [Set.indicator_of_mem ((integral_iff B S hS x).mpr hx), Set.indicator_of_mem hx]
    simp only [realGramTransform, complexGramTransform, real_row, complex_row, finite_row,
      fun v => finite_transform B hs v (ν v) (hν v), Finset.prod_mul_distrib]
    exact cancel_factors (determinant_product B S hS) _ _ _
  · rw [Set.indicator_of_notMem (mt (integral_iff B S hS x).mp hx), Set.indicator_of_notMem hx]

end TensorFourier

/-- Factorization of the Lie Fourier transform with self-dual local measures. -/
theorem tensorFourier : TensorFourierStatement.{u} := by
  intro k _ _
  let ψ := standardGlobalAdditiveCharacter k
  refine ⟨⟨ψ.continuous_complex, ψ.complex_ne_one, ?_, ψ.norm_complex⟩, ?_⟩
  · intro x
    change ((standardGlobalAdditiveCharacter k (diagonal k x) : Circle) : ℂ) = 1
    rw [standardGlobalAdditiveCharacter_diagonal, Circle.coe_one]
  intro n B hs
  have hev := FiniteAdelicGL.eventually_localIntegral k n
    (AdelicGL.finite k n (GeneralLinearGroupPoints.adelicEquiv k n (gramPoint B)))
  refine ⟨(Filter.eventually_cofinite.mp hev).toFinset ∪ standardGlobalAdditiveSupport k, ?_⟩
  intro S hS ΦR ΦC Φv hΦ G _ c
  have hK : ∀ v ∉ S, finiteComponent k n v (gramPoint B) ∈ FiniteAdelicGL.localIntegral k n v := by
    intro v hv
    by_contra hc
    exact hv (hS (Finset.mem_union_left _ ((Filter.eventually_cofinite.mp hev).mem_toFinset.mpr hc)))
  have hψ : standardGlobalAdditiveSupport k ⊆ S := Finset.Subset.trans (Finset.subset_union_right) hS
  constructor
  · simp only [IsLieSchwartz, Function.comp_apply, Equiv.apply_symm_apply]
    exact restrictedTensor_mem_schwartzBruhat k n S ΦR ΦC Φv hΦ
  · intro x
    simp only [lieFourier, Function.comp_apply, Equiv.apply_symm_apply]
    exact TensorFourier.row_transform B hs S hK hψ ΦR ΦC Φv _

end Langlands.Endoscopy.LieGlobal
