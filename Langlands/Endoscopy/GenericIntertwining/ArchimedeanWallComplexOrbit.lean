import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexConvolution
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealOrbit

/-! # Product tests from complex root orbits -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel

open Langlands.RealReductive Langlands.Archimedean ArchimedeanFactors
open Langlands.LocalFactor.Archimedean.RealSwapGamma
open private continue_eq from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallProductTests
open private test_linear from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealOrbit
open _root_.MeasureTheory Set Filter
open scoped Matrix Real ComplexConjugate _root_.Topology

universe u v b d i

/-- The circle in the compact root group. -/
def circle (t : ℝ) : SU :=
  ⟨!![Complex.exp (t * Complex.I), 0; 0, Complex.exp (-(t * Complex.I))], by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.star_eq_conjTranspose, Matrix.mul_apply,
        Fin.sum_univ_two, ← Complex.exp_conj, ← Complex.exp_add]
    · simp [Matrix.det_fin_two, ← Complex.exp_add]⟩

theorem circle_val (t : ℝ) : (circle t).val =
    !![Complex.exp (t * Complex.I), 0; 0, Complex.exp (-(t * Complex.I))] := rfl

/-- Transformation under left translations by the diagonal circle. -/
def Weight (m : ℤ) (f : C(SU, ℂ)) : Prop :=
  ∀ t : ℝ, ∀ k, f (circle t * k) = Complex.exp (m * (t * Complex.I)) * f k

theorem weight_power (v : Fin 2 → ℂ) (p q : ℕ) : Weight ((p : ℤ) - q) (power v p q) := by
  intro t k
  have he (i : Fin 2) : row i v (circle t * k) = (circle t).val i i * row i v k := by
    fin_cases i <;> simp [row_apply, circle_val, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [power_apply, he, he, mul_pow, mul_pow, power_apply]
  rw [show (circle t).val 0 0 = Complex.exp (t * Complex.I) from rfl,
    show (circle t).val 1 1 = Complex.exp (-(t * Complex.I)) from rfl]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_mul_mul_comm, ← Complex.exp_add]
  push_cast
  congr 2
  ring

theorem Weight.orthogonal {m : ℤ} {f : C(SU, ℂ)} (h : Weight m f)
    (μ : Measure SU) [μ.IsHaarMeasure] (v : Fin 2 → ℂ) (p q : ℕ)
    (hne : ((p : ℤ) - q).natAbs ≠ m.natAbs) : pairing μ (power v p q) f = 0 := by
  let n : ℤ := (p : ℤ) - q + m
  have hn : n ≠ 0 := by unfold n; omega
  let t : ℝ := π / n
  have he : Complex.exp ((↑((p : ℤ) - q) : ℂ) * (t * Complex.I)) *
      Complex.exp (m * (t * Complex.I)) = -1 := by
    rw [← Complex.exp_add, ← add_mul, ← Int.cast_add]
    change Complex.exp ((n : ℂ) * (((π / n : ℝ) : ℂ) * Complex.I)) = -1
    rw [Complex.ofReal_div, Complex.ofReal_intCast, ← mul_assoc,
      mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hn), Complex.exp_pi_mul_I]
  have hi := integral_mul_left_eq_self (μ := μ) (fun k => power v p q k * f k) (circle t)
  simp_rw [weight_power v p q t, h t, mul_mul_mul_comm (Complex.exp _) _ (Complex.exp _), he] at hi
  rw [integral_const_mul] at hi
  rw [pairing_apply]
  linear_combination -hi / 2

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup}
  {τ : HilbertRepresentation.{v,d} Q.zeroLeviSubgroup}
  {p : ℂ → P.ComplexDual} {q : ℂ → Q.ComplexDual}
  {A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z))}
  {B : ∀ z, (Ind Q τ (q z)).IntertwiningMap (Ind P σ (p z))}
  {x : P.ComplexDual} {y : Q.ComplexDual} {z : ℂ}
  {X : P.normalizedInductionSmooth σ x →ₗ[ℂ] C(SU, ℂ)}
  {Y : Q.normalizedInductionSmooth τ y →ₗ[ℂ] C(SU, ℂ)}
  {m : ℤ} {g : ℂ → ℂ}

/-- A compact restriction of each picture, of specified source weight, on which the initial
integral is given by the planar chart on an accumulating set. -/
structure Orbit (x : P.ComplexDual) (y : Q.ComplexDual)
    (A : ∀ z, (Ind P σ (p z)).IntertwiningMap (Ind Q τ (q z)))
    (X : P.normalizedInductionSmooth σ x →ₗ[ℂ] C(SU, ℂ))
    (Y : Q.normalizedInductionSmooth τ y →ₗ[ℂ] C(SU, ℂ)) (m : ℤ) (g : ℂ → ℂ) : Prop where
  weight : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact, Weight m (X F)
  integral : ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
    ∃ a : ℂ, ∃ᶠ z in 𝓝[≠] a, 0 < (g z).re ∧ (g z).im ≠ 0 ∧
      Y (inPicture x y (A z) F) = convolution (g z) (X F)

set_option maxHeartbeats 600000 in
theorem Orbit.eval (h : Orbit x y A X Y m g)
    (ha : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : MeromorphicTests A) (hc : ContinuousTestsAt A z)
    (hg : Differentiable ℂ g) (hz : (g z).im ≠ 0)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact)
    (μ : Measure SU) [μ.IsHaarMeasure] (v : Fin 2 → ℂ) (j l : ℕ) :
    pairing μ (power v j l) (Y (inPicture x y (A z) F)) =
      eigenvalue j l (g z) * pairing μ (power v j l) (X F) := by
  let L := pairing μ (power v j l)
  obtain ⟨hm, hcon⟩ := test_linear ha hA hc hF (L.toLinearMap.comp Y)
  obtain ⟨a, he⟩ := h.integral F hF
  refine continue_eq hm (g := fun w => eigenvalue j l (g w) * L (X F)) (a := a)
    (fun w _ => (meromorphic_eigenvalue j l (hg.analyticAt w)).mul (MeromorphicAt.const _ _))
    ?_ hcon (((continuous_eigenvalue j l hz).comp hg.continuous.continuousAt).mul continuousAt_const)
  refine he.mono fun w hw => ?_
  obtain ⟨hr, hn, he⟩ := hw
  change L (Y _) = _
  rw [he]
  exact pairing_convolution μ hr hn v j l (X F)

set_option maxHeartbeats 900000 in
theorem Orbit.product (h : Orbit x y A X Y m g) (h' : Orbit y x B Y X m (-g))
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hb : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : MeromorphicTests A) (hB : MeromorphicTests B)
    (hc : ContinuousTestsAt A z) (hd : ContinuousTestsAt B z)
    (hg : Differentiable ℂ g) (hz : (g z).im ≠ 0)
    {F : P.normalizedInductionSmooth σ x} (hF : F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact) :
    X (inPicture x x ((B z).comp (A z)) F) = (inducedPair m.natAbs (g z))⁻¹ • X F := by
  have hz' : ((-g) z).im ≠ 0 := by simpa using hz
  rw [inPicture_comp x y]
  apply sub_eq_zero.mp
  apply eq_zero_of_power Measure.haar
  intro v j l
  rw [map_sub, map_smul, smul_eq_mul, h'.eval ha hB hd hg.neg hz'
    (inPicture_kFinite x y (A z) hF), h.eval hb hA hc hg hz hF, Pi.neg_apply,
    ← mul_assoc, mul_comm (eigenvalue _ _ _), opposite j l hz]
  by_cases he : ((j : ℤ) - l).natAbs = m.natAbs
  · rw [he, sub_self]
  · rw [(h.weight F hF).orthogonal _ v j l he, mul_zero, mul_zero, sub_self]

set_option maxHeartbeats 700000 in
theorem productTests {ι : Type i} {D : WallSpectrum}
    (X : ι → P.normalizedInductionSmooth σ x →ₗ[ℂ] C(SU, ℂ))
    (Y : ι → Q.normalizedInductionSmooth τ y →ₗ[ℂ] C(SU, ℂ))
    (sep : ∀ F V, (∀ j, X j F 1 = X j V 1) → F = V)
    (h : ∀ j, Orbit x y A (X j) (Y j) m g) (h' : ∀ j, Orbit y x B (Y j) (X j) m (-g))
    (ha : Langlands.Archimedean.IsAdmissible σ.action P.zeroLevi.maximalCompact)
    (hb : Langlands.Archimedean.IsAdmissible τ.action Q.zeroLevi.maximalCompact)
    (hA : CurveRegularity A) (hB : CurveRegularity B)
    (hg : Differentiable ℂ g) (hreg : ∃ a, (g a).im ≠ 0)
    (hD : ∀ z, D.density z = inducedPair m.natAbs (g z)) : ProductTests D x A B := by
  intro F hF L
  obtain ⟨a, ha'⟩ := hreg
  have hin : ∀ᶠ z in 𝓝[≠] a, (g z).im ≠ 0 :=
    ((Complex.continuous_im.comp hg.continuous).continuousAt.eventually_ne ha').filter_mono
      nhdsWithin_le_nhds
  refine ⟨a, Filter.Eventually.frequently ?_⟩
  filter_upwards [hA.2.1 a, hB.2.1 a, hin] with z hc hd hz
  have he : inPicture x x ((B z).comp (A z)) F = (D.density z)⁻¹ • F := by
    apply sep
    intro j
    rw [map_smul, hD, (h j).product (h' j) ha hb hA.1 hB.1 hc hd hg hz hF]
  unfold pictureCoefficient
  rw [he, map_smul, map_smul, smul_eq_mul]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel
