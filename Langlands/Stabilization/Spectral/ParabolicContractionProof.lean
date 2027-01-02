import Langlands.Stabilization.Spectral.ParabolicContraction
import Langlands.Global.InfiniteAdelicLeviWeightBasis
import Langlands.Automorphic.GroupSchemeAdaptedCasimirWithForm
import Langlands.Geometry.Manifold.SmoothGroupConjugationLie

/-! # Contraction by the inverse trace form modulo the unipotent radical -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff Matrix
open Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.Geometry.Manifold Langlands.Geometry.Manifold.MatrixCoefficientLie
open Langlands.Geometry.Manifold.AdaptedCasimirAssembly
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Spectral

private theorem gradedContraction {V : Type} [AddCommGroup V] [Module ℝ V] {m n : ℕ}
    (b : Module.Basis (Fin m) ℝ V) (w : Fin m → ℤ)
    (B : LinearMap.BilinForm ℝ V) (hs : ∀ x y, B x y = B y x)
    (ho : ∀ i j, w i + w j ≠ 0 → B (b i) (b j) = 0)
    (Z : Fin n → V) (J : Finset (Fin n))
    (hinv : ∀ Y, (∑ i, ((if i ∈ J then -1 else 1) * B Y (Z i)) • Z i) = Y)
    (A : V) (D : V →ₗ[ℝ] ℝ) (E : V →ₗ[ℝ] ℂ)
    (hzero : ∀ i, 0 ≤ w i → D (b i) = B A (b i))
    (hpos : ∀ i, 0 < w i → E (b i) = 0)
    (hJ : ∀ i ∈ J, D (Z i) = 0) :
    (∑ i, Complex.ofReal (D (Z i)) * E (Z i)) = E A := by
  let R := ∑ i, D (Z i) • Z i
  have hR (Y : V) : B R Y = D Y := by
    rw [hs]
    refine Eq.trans ?_ (congrArg D (hinv Y))
    simp only [R, map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : i ∈ J
    · simp [hJ i hi]
    · simp [hi, mul_comm]
  let W := R - A
  let P := ∑ i, if 0 < w i then b.repr W i • b i else (0 : V)
  have horth : B (W - P) = 0 := by
    apply b.ext
    intro j
    rw [LinearMap.zero_apply, LinearMap.BilinForm.sub_left, sub_eq_zero]
    by_cases hj : 0 ≤ w j
    · have hw : B W (b j) = 0 := by
        rw [show W = R - A from rfl, LinearMap.BilinForm.sub_left, hR, hzero j hj, sub_self]
      rw [hw, hs]
      symm
      unfold P
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro i _
      split
      · rw [map_smul, ho j i (by omega), smul_zero]
      · exact map_zero _
    · rw [hs, hs P]
      conv_lhs => rw [← b.sum_repr W]
      unfold P
      rw [map_sum, map_sum]
      apply Finset.sum_congr rfl
      intro i _
      split
      · rfl
      · rw [map_smul, ho j i (by omega), smul_zero, map_zero]
  have hWP : W = P := by
    apply sub_eq_zero.mp
    exact (hinv (W - P)).symm.trans (by simp [horth])
  have hE : E R = E A := by
    apply sub_eq_zero.mp
    rw [← map_sub]
    change E W = 0
    rw [hWP]
    unfold P
    rw [map_sum]
    apply Finset.sum_eq_zero
    intro i _
    split
    · rename_i hi
      rw [map_smul, hpos i hi, smul_zero]
    · exact map_zero _
  simpa only [R, map_sum, map_smul, Complex.real_smul] using hE

private theorem trace_conjugate {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {H : Type} [TopologicalSpace H] [ChartedSpace V H] [Group H] [LieGroup 𝓘(ℝ, V) ∞ H]
    {K : Type} [RCLike K] {n : ℕ} (φ : H →* GL (Fin n) K)
    (hf : ∀ i j, ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, K) ∞ (fun x => (φ x).val i j))
    (k : H) (X Y : GroupLieAlgebra 𝓘(ℝ, V) H) :
    let f := (Units.coeHom _).comp φ
    let D := matrixDifferential 𝓘(ℝ, V) f
    let T := groupTangentConjugation 𝓘(ℝ, V) k
    Matrix.trace (D (T X) * D (T Y)) = Matrix.trace (D X * D Y) := by
  intro f D T
  let g := f.comp (MulAut.conj k).toMonoidHom
  have hg (x : H) : g x = (φ k).val * f x * ((φ k)⁻¹).val := by
    change (φ (k * x * k⁻¹)).val = _
    rw [map_mul, map_mul, map_inv]
    rfl
  have hd (Z : GroupLieAlgebra 𝓘(ℝ, V) H) :
      D (T Z) = matrixDifferential 𝓘(ℝ, V) g Z := by
    ext i j
    exact (mvfderiv_comp_apply_of_eq (I := 𝓘(ℝ, V)) (I' := 𝓘(ℝ, V)) (1 : H)
      ((hf i j).mdifferentiableAt (by simp))
      ((contMDiff_conjugation 𝓘(ℝ, V) k).mdifferentiableAt (by simp))
      (show k * 1 * k⁻¹ = (1 : H) by group) Z).symm
  rw [hd, hd]
  exact trace_matrixDifferential_conj (f := f) hf (φ k) hg X Y

set_option maxHeartbeats 1800000 in
set_option synthInstance.maxHeartbeats 140000 in
theorem parabolicContraction : ParabolicContractionStatement := by
  intro F _ _ G Q M U _ _ _ _ q u l hG hq hu hl d e N n hs hm ρ X J k
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothChartedSpace F M hm
  let := smoothLieGroup F G hs
  intro R I L Z A D E hinv hLevi hU hJ
  let V := GroupLieAlgebra 𝓘(ℝ, smoothModel F d) (InfiniteAdelicGroupPoints F G)
  let Places := Σ v : NumberField.InfinitePlace F, Fin v.mult
  let B := traceForm (E := smoothModel F d)
    (𝕜' := fun v : Places => v.1.Completion) (N' := fun _ => Fin N)
    (fun v => placeMatrix F G ρ v.1)
  have hB (x y : V) : B x y = weightedTangentPairing hs ρ x y := by
    unfold B weightedTangentPairing
    rw [algebraTrace_infiniteAdeleRing, traceForm_apply, Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro v _
    change (∑ _ : Fin v.mult, RCLike.re (Matrix.trace
      (matrixDifferential I (placeMatrix F G ρ v) x *
        matrixDifferential I (placeMatrix F G ρ v) y))) = _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    apply congrArg ((v.mult : ℝ) * ·)
    apply congrArg RCLike.re
    let p := Pi.evalRingHom (fun w : NumberField.InfinitePlace F => w.Completion) v
    change _ = p (Matrix.trace (adelicTangentMatrix F hs ρ x * adelicTangentMatrix F hs ρ y))
    rw [matrixDifferential_placeMatrix, matrixDifferential_placeMatrix,
      AddMonoidHom.map_trace, Matrix.map_mul]
  have hsym (x y : V) : B x y = B y x := by
    rw [hB, hB]
    unfold weightedTangentPairing
    rw [Matrix.trace_mul_comm]
  have hconj (g : InfiniteAdelicGroupPoints F G) (x y : V) :
      B (groupTangentConjugation I g x) (groupTangentConjugation I g y) = B x y := by
    unfold B
    rw [traceForm_apply, traceForm_apply]
    apply Finset.sum_congr rfl
    rintro ⟨v, _⟩ _
    apply congrArg RCLike.re
    have hf (i j : Fin N) : ContMDiff I 𝓘(ℝ, v.Completion) ∞
        (fun g => placeMatrix F G ρ v g i j) := by
      simp_rw [placeMatrix_apply]
      exact contMDiff_placePointValue F G hs v _
    exact trace_conjugate (V := smoothModel F d)
      ((ρ.affineMatrix (CommAlgCat.of F v.Completion)).comp (atPlace F G v).toMonoidHom)
      hf g x y
  have hZ (Y : V) : (∑ i, ((if i ∈ J then -1 else 1) * B Y (Z i)) • Z i) = Y := by
    let T := groupTangentConjugation I k
    let Y' := groupTangentConjugation I k⁻¹ Y
    have ht : T Y' = Y := groupTangentConjugation_apply_inv I k Y
    refine Eq.trans ?_ ((congrArg T (hinv Y')).trans ht)
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hh : B Y (Z i) = weightedTangentPairing hs ρ Y' (X i) := by
      exact (congrArg (fun y => B y (Z i)) ht.symm).trans
        ((hconj k Y' (X i)).trans (hB Y' (X i)))
    rw [hh, map_smul]
  obtain ⟨t, m, b, w, heig, -, hz, hzl, hp, -⟩ :=
    leviTangentWeightBasis F G Q M U q u l hG hq hu hl hs hm
  have ho (i j : Fin m) (hij : w i + w j ≠ 0) : B (b i) (b j) = 0 := by
    have h := hconj (M.affinePointsTarget (l ≫ q) R t) (b i) (b j)
    rw [heig, heig, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] at h
    have hn : (2 : ℝ) ^ (w i + w j) ≠ 1 := by
      rw [← zpow_zero (2 : ℝ)]
      exact (zpow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective.ne hij
    exact (mul_eq_zero.mp (show ((2 : ℝ) ^ (w i + w j) - 1) * B (b i) (b j) = 0 by
      rw [sub_mul, h, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hn)
  have hrad (i : Fin m) (hi : 0 < w i) : D (b i) = 0 ∧ E (b i) = 0 := by
    obtain ⟨c, hc, h1, hr, hvel⟩ := hp i hi
    rw [← hvel]
    exact hU c hc h1 hr
  refine gradedContraction b w B hsym ho Z J hZ (L A) D E ?_ (fun i hi => (hrad i hi).2) hJ
  intro i hi
  rcases hi.eq_or_lt with h | h
  · obtain ⟨y, hy⟩ := hz i h.symm
    rw [← hy]
    exact (hLevi y).trans (hB _ _).symm
  · refine (hrad i h).1.trans (Eq.symm ((hsym (L A) (b i)).trans ?_))
    change L A ∈ LinearMap.ker (B (b i))
    refine (Submodule.span_le.mpr ?_) (hzl A)
    rintro _ ⟨j, hj, rfl⟩
    change w j = 0 at hj
    exact ho i j (by omega)

end Langlands.Stabilization.Spectral
