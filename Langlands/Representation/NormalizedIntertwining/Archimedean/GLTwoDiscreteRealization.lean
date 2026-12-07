import Langlands.Representation.NormalizedIntertwining.Archimedean.GLTwoDiscreteTransform
import Langlands.Representation.NormalizedIntertwining.Archimedean.CircleDistribution
import Langlands.Representation.NormalizedIntertwining.Archimedean.DistributionTransformSmooth
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizingFactor
import Langlands.Representation.Archimedean.RealTemperedIrreducibleProof

/-!
# Discrete series blocks of `GL_2(ℝ)` as distributional quotients of a principal series

Let `b` be an irreducible admissible block of `GL_2(ℝ)` whose Langlands parameter is the real
induction block of a complex character datum `d` of positive weight. This module constructs
a finite-order distribution on `O(2)` whose transform maps the `K`-finite functions of the
principal series of `(cLow d, cHigh d)` onto the `K`-finite functions of `b`. See the paired
Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Topology Matrix.Norms.Operator TensorProduct
open MeasureTheory Complex

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean.GLTwoDiscreteRealization

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open Langlands.LocalFactor.Archimedean
open Langlands.NormalizedIntertwining.Archimedean
open Langlands.NormalizedIntertwining.Archimedean.GLTwoHolomorphic
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestVector
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestExpansion
open Langlands.NormalizedIntertwining.Archimedean.GLTwoLowestTransform
open Langlands.NormalizedIntertwining.Archimedean.GLTwoWeightVectors
open Langlands.NormalizedIntertwining.Archimedean.GLTwoPrincipalKFinite
open Langlands.NormalizedIntertwining.Archimedean.GLTwoDiscreteTransform
open Langlands.NormalizedIntertwining.Archimedean.CircleDistribution
open Langlands.NormalizedIntertwining.Archimedean.DistributionTransformSmooth
open Langlands.Archimedean.RealBlockFourierFinite

local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "GL2" => Langlands.GeneralLinear 2 ℝ
local notation "K2" => unitaryCompact ℝ 2

/-! ## Distribution transforms as left Fourier multipliers -/

theorem isFourierMultiplier_distributionTransform [MeasurableSpace K2] [BorelSpace K2] {r : ℕ}
    (D : Fin r → List M2) (c : Fin r → ℂ) (ν : Fin r → Measure K2)
    (hν : ∀ j, IsFiniteMeasure (ν j)) {lam : ℤ → ℂ}
    (hsum : ∀ f : GL2 → ℂ, ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f → ∀ g : GL2,
      HasSum (fun n => lam n * blockFourierCoefficient 2 0 n f g / (2 * Real.pi))
        (distributionTransform ℝ D c ν f g)) :
    IsFourierMultiplier lam (distributionTransform ℝ D c ν) :=
  ⟨fun _ hf => (distributionTransform_smooth D c ν hν hf).1,
    fun _ hf X => (distributionTransform_smooth D c ν hν hf).2 X, hsum⟩

/-- Every polynomially bounded symbol is the symbol of a distribution transform with finite
measures and skew-symmetric letters. -/
theorem exists_fourierMultiplier {lam : ℤ → ℂ} {C : ℝ} {p : ℕ}
    (hlam : ∀ n : ℤ, ‖lam n‖ ≤ C * (1 + |(n : ℝ)|) ^ p) :
    letI : MeasurableSpace K2 := borel _
    ∃ (r : ℕ) (D : Fin r → List M2) (c : Fin r → ℂ) (ν : Fin r → Measure K2),
      (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
      IsFourierMultiplier lam (distributionTransform ℝ D c ν) := by
  let _ : MeasurableSpace K2 := borel _
  have _ : BorelSpace K2 := ⟨rfl⟩
  obtain ⟨r, D, c, ν, hν, hD, hsum⟩ := exists_circleDistribution hlam
  exact ⟨r, D, c, ν, hν, hD, isFourierMultiplier_distributionTransform D c ν hν hsum⟩

/-- The lifted symbol of a polynomially bounded symbol is polynomially bounded. -/
theorem norm_liftMult_le {μ : ℤ → ℂ} {C : ℝ} {q : ℕ} (m : ℕ)
    (hμ : ∀ n : ℤ, ‖μ n‖ ≤ C * (1 + |(n : ℝ)|) ^ q) (n : ℤ) :
    ‖liftMult m μ n‖ ≤ (C * (1 + m) ^ m) * (1 + |(n : ℝ)|) ^ (m + q) := by
  have hC : 0 ≤ C := by
    have := hμ 0
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one] at this
    exact (norm_nonneg _).trans this
  unfold liftMult
  set a := ((|n| + m - 1) / 2).toNat with ha
  have hn0 := abs_nonneg n
  have haz : (a : ℤ) ≤ |n| + m := by omega
  have har : (a : ℝ) ≤ (1 + m) * (1 + |(n : ℝ)|) := by
    have h1 : (a : ℝ) ≤ |(n : ℝ)| + m := by
      have := (Int.cast_le (R := ℝ)).mpr haz
      push_cast at this
      exact this
    nlinarith [abs_nonneg (n : ℝ), (Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  rw [norm_mul, Complex.norm_natCast]
  calc ((a.choose m : ℕ) : ℝ) * ‖μ n‖
      ≤ ((1 + m) * (1 + |(n : ℝ)|)) ^ m * (C * (1 + |(n : ℝ)|) ^ q) := by
        apply mul_le_mul _ (hμ n) (norm_nonneg _) (by positivity)
        calc ((a.choose m : ℕ) : ℝ) ≤ ((a ^ m : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.choose_le_pow a m)
          _ = (a : ℝ) ^ m := by push_cast; ring
          _ ≤ _ := pow_le_pow_left₀ (Nat.cast_nonneg a) har m
    _ = _ := by rw [mul_pow, pow_add]; ring

/-! ## `K`-finiteness of weight vectors and the group `O(2)` -/

theorem epsUnit_mem : epsUnit ∈ K2 := by
  rw [mem_unitaryCompact_iff, coe_epsUnit]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply]

/-- Every weight vector is `O(2)`-finite: its right `O(2)`-translates lie in the span of
`w_{a,q,u,v}` and `w_{a,q,v,u}`. -/
theorem weightVector_mem_kFiniteVectors (a : ℂ) (q : ℕ) (u v : ℤ) :
    weightVector a q u v ∈ kFiniteVectors (Whittaker.rightTranslation ℂ GL2) K2 := by
  rw [mem_kFiniteVectors_iff]
  set W := Submodule.span ℂ ({weightVector a q u v, weightVector a q v u} : Set (GL2 → ℂ))
  have hW : FiniteDimensional ℂ W :=
    FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
  refine Submodule.finiteDimensional_of_le (S₂ := W) (Submodule.span_le.mpr ?_)
  rintro _ ⟨⟨k, hk⟩, rfl⟩
  obtain ⟨θ, rfl | rfl⟩ := unitaryCompact_two_cases hk
  · have e : Whittaker.rightTranslation ℂ GL2 (blockRotation 2 0 θ) (weightVector a q u v) =
        Complex.exp (((v - u : ℤ) : ℂ) * θ * I) • weightVector a q u v := by
      funext g
      exact weightVector_mul_rot a q u v θ g
    change Whittaker.rightTranslation ℂ GL2 (blockRotation 2 0 θ) (weightVector a q u v) ∈ W
    rw [e]
    exact W.smul_mem _ (Submodule.subset_span (by simp))
  · have e : Whittaker.rightTranslation ℂ GL2 (blockRotation 2 0 θ * epsUnit)
        (weightVector a q u v) =
        ((-1) ^ q * Complex.exp (((u - v : ℤ) : ℂ) * θ * I)) • weightVector a q v u := by
      funext g
      change weightVector a q u v (g * (blockRotation 2 0 θ * epsUnit)) = _
      rw [← mul_assoc, weightVector_mul_epsUnit, weightVector_mul_rot, Pi.smul_apply,
        smul_eq_mul]
      ring
    change Whittaker.rightTranslation ℂ GL2 (blockRotation 2 0 θ * epsUnit)
      (weightVector a q u v) ∈ W
    rw [e]
    exact W.smul_mem _ (Submodule.subset_span (by simp))

/-! ## Stability of the `K`-finite functions of a block -/

theorem rightDerivative_mem_KFinite (b : Block ℝ 2) {f : GL2 → ℂ} (hf : f ∈ b.KFinite)
    (X : M2) : rightDerivative (matrixModel ℝ 2) X f ∈ b.KFinite :=
  ⟨b.derivative X f hf.1, rightDerivative_mem_kFiniteVectors b.space K2 b.smooth
    (fun k _ f hf => b.translate k f hf) hf X⟩

theorem rightTranslation_mem_KFinite (b : Block ℝ 2) {f : GL2 → ℂ} (hf : f ∈ b.KFinite)
    {k : GL2} (hk : k ∈ K2) : Whittaker.rightTranslation ℂ GL2 k f ∈ b.KFinite :=
  rightTranslation_mem_kFiniteFunctions b.space K2 (fun k _ f hf => b.translate k f hf) hf hk

/-! ## Realization from a holomorphic lowest weight vector -/

/-- Let `b` be an irreducible block of `GL_2(ℝ)` containing a nonzero `K`-finite function `φ`
that is holomorphic of eigenvalue `2t + k`, has central derivative `2t` and right weight
`k = m + 1`, `m ≥ 1`. Let `χ` be characters whose principal series contains the `K`-finite
vectors `P_j = hiP t m j`, and these span its `K`-finite functions. Then a distribution
transform maps the `K`-finite functions of the principal series onto those of `b`. -/
theorem realization_of_lowestVector (b : Block ℝ 2)
    (hirr : b.IsIrreducibleAdmissible) (χ : ℕ → ℝˣ → ℂ) (t : ℂ) (m : ℕ)
    (hm : 0 < m)
    (hspan : ∀ f ∈ kFiniteFunctions (principalSeries ℝ 2 χ) K2,
      f ∈ Submodule.span ℂ (Set.range (hiP t m)))
    (hPK : ∀ j, hiP t m j ∈ kFiniteFunctions (principalSeries ℝ 2 χ) K2)
    {φ : GL2 → ℂ} (hφ : φ ∈ b.KFinite) (hφ0 : φ ≠ 0)
    (hholo : IsHoloEigen (2 * t + ((m + 1 : ℕ) : ℂ)) φ)
    (hcent : ∀ g, rightDerivative (matrixModel ℝ 2) 1 φ g = 2 * t * φ g)
    (hrot : ∀ g θ, φ (g * blockRotation 2 0 θ) =
      Complex.exp (((m + 1 : ℕ) : ℂ) * θ * I) * φ g) :
    letI : MeasurableSpace K2 := borel _
    ∃ (r : ℕ) (D : Fin r → List M2) (c : Fin r → ℂ) (ν : Fin r → Measure K2),
      (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
      (∀ f ∈ kFiniteFunctions (principalSeries ℝ 2 χ) K2,
        distributionTransform ℝ D c ν f ∈ b.KFinite) ∧
      ∀ f ∈ b.KFinite, ∃ f' ∈ kFiniteFunctions (principalSeries ℝ 2 χ) K2,
        distributionTransform ℝ D c ν f' = f := by
  let _ : MeasurableSpace K2 := borel _
  have _ : BorelSpace K2 := ⟨rfl⟩
  have hs : ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ φ := b.smooth φ hφ.1
  obtain ⟨C, N, hgrowth⟩ := b.moderateGrowth φ hφ.1
  obtain ⟨μ, Kμ, q, hμ, hsumE⟩ := exists_lowestTransform t m hs hholo hcent hrot hgrowth
  obtain ⟨r', D', c', ν', -, -, hT'⟩ := exists_fourierMultiplier hμ
  obtain ⟨r, D, c, ν, hν, hD, hT⟩ := exists_fourierMultiplier (norm_liftMult_le m hμ)
  have hT'E : distributionTransform ℝ D' c' ν' (lowestVector t (m + 1)) = φ := by
    funext g
    exact (hT'.hasSum _ (contMDiff_lowestVector t (m + 1)) g).unique (hsumE g)
  have hRT : ∀ (y : GL2) (f : GL2 → ℂ), distributionTransform ℝ D c ν
      (Whittaker.rightTranslation ℂ GL2 y f) =
        Whittaker.rightTranslation ℂ GL2 y (distributionTransform ℝ D c ν f) :=
    fun y f => distributionTransform_rightTranslation D c ν y f
  set T := distributionTransform ℝ D c ν with hTdef
  have hPm : T (hiP t m m) = φ := (hiP_eq_lowestVector t hT hT').trans hT'E
  have hsmoothPS : ∀ f ∈ kFiniteFunctions (principalSeries ℝ 2 χ) K2,
      ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f := fun f hf => hf.1.1
  -- `T P_j = 0` for `0 ≤ j ≤ m - 1`
  have hzero : ∀ j : ℕ, j ≤ m - 1 → T (hiP t m j) = 0 := by
    intro j hj
    have e : hiP t m j = weightVector (t - 3 * ((m + 1 : ℕ) : ℂ) / 2 + 1) (m + 1)
        ((m - 1 - j : ℕ) : ℤ) ((j : ℕ) : ℤ) := by
      unfold hiP
      congr 1
      omega
    rw [e]
    exact hT.weightVector_eq_zero _ _ _ _ (fun n hn => liftMult_eq_zero m μ (by omega))
  -- `T P_j ∈ b` for `j ≥ m`, by the tridiagonal recursion
  have hup : ∀ i : ℕ, T (hiP t m ((m : ℤ) + i)) ∈ b.KFinite ∧
      T (hiP t m ((m : ℤ) + i - 1)) ∈ b.KFinite := by
    intro i
    induction i with
    | zero =>
      refine ⟨by simpa [hPm] using hφ, ?_⟩
      have h0 := hzero (m - 1) le_rfl
      rw [show ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 by omega] at h0
      simp only [Nat.cast_zero, add_zero, h0]
      exact zero_mem _
    | succ i ih =>
      have e2 : (m : ℤ) + ((i + 1 : ℕ) : ℤ) - 1 = (m : ℤ) + i := by push_cast; ring
      have e3 : (m : ℤ) + ((i + 1 : ℕ) : ℤ) = ((m : ℤ) + i) + 1 := by push_cast; ring
      rw [e2, e3]
      refine ⟨?_, ih.1⟩
      have hrec := congrArg T (rightDerivative_e12_hiP t m ((m : ℤ) + i))
      rw [← hT.deriv _ (contMDiff_hiP t m _), hT.map_lin3 (contMDiff_hiP _ _ _)
        (contMDiff_hiP _ _ _) (contMDiff_hiP _ _ _)] at hrec
      have ha : ((m : ℂ) - 1 - (((m : ℤ) + i : ℤ) : ℂ)) ≠ 0 := by
        push_cast
        intro h
        exact Nat.cast_add_one_ne_zero (R := ℂ) i (by linear_combination -h)
      have hI : (2 * I : ℂ) ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
      have key : T (hiP t m ((m : ℤ) + i + 1)) =
          ((m : ℂ) - 1 - (((m : ℤ) + i : ℤ) : ℂ))⁻¹ •
            ((2 * I) • rightDerivative (matrixModel ℝ 2) e12 (T (hiP t m ((m : ℤ) + i))) -
              (2 * (((m : ℤ) + i : ℤ) : ℂ) - m + 1) • T (hiP t m ((m : ℤ) + i)) -
              (-(((m : ℤ) + i : ℤ) : ℂ)) • T (hiP t m ((m : ℤ) + i - 1))) := by
        rw [hrec]
        funext g
        simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
        field_simp
        ring
      rw [key]
      exact b.KFinite.smul_mem _ (sub_mem (sub_mem
        (b.KFinite.smul_mem _ (rightDerivative_mem_KFinite b ih.1 e12))
        (b.KFinite.smul_mem _ ih.1)) (b.KFinite.smul_mem _ ih.2))
  -- `T P_j ∈ b` for `j ≤ -1`, by right translation with `ε`
  have heps : ∀ j : ℤ, Whittaker.rightTranslation ℂ GL2 epsUnit
      (hiP t m ((m : ℤ) - 1 - j)) = ((-1 : ℂ) ^ (m + 1)) • hiP t m j := by
    intro j
    funext g
    show hiP t m ((m : ℤ) - 1 - j) (g * epsUnit) = _
    unfold hiP
    rw [weightVector_mul_epsUnit, sub_sub_cancel, Pi.smul_apply, smul_eq_mul]
  have hdown : ∀ j : ℤ, T (hiP t m ((m : ℤ) - 1 - j)) ∈ b.KFinite →
      T (hiP t m j) ∈ b.KFinite := by
    intro j hj
    have h1 : T (Whittaker.rightTranslation ℂ GL2 epsUnit (hiP t m ((m : ℤ) - 1 - j))) =
        ((-1 : ℂ) ^ (m + 1)) • T (hiP t m j) := by
      rw [heps, hT.map_smul (contMDiff_hiP _ _ _)]
    rw [hRT] at h1
    have h2 : T (hiP t m j) = ((-1 : ℂ) ^ (m + 1)) •
        Whittaker.rightTranslation ℂ GL2 epsUnit (T (hiP t m ((m : ℤ) - 1 - j))) := by
      rw [h1, smul_smul, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
    rw [h2]
    exact b.KFinite.smul_mem _ (rightTranslation_mem_KFinite b hj epsUnit_mem)
  have hTP : ∀ j : ℤ, T (hiP t m j) ∈ b.KFinite := by
    intro j
    rcases lt_or_ge j 0 with hj | hj
    · apply hdown
      obtain ⟨i, hi⟩ : ∃ i : ℕ, (m : ℤ) - 1 - j = (m : ℤ) + i := ⟨(-1 - j).toNat, by omega⟩
      rw [hi]
      exact (hup i).1
    · rcases lt_or_ge j m with hjm | hjm
      · obtain ⟨j', rfl⟩ : ∃ j' : ℕ, j = j' := ⟨j.toNat, by omega⟩
        rw [hzero j' (by omega)]
        exact zero_mem _
      · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = (m : ℤ) + i := ⟨(j - m).toNat, by omega⟩
        exact (hup i).1
  -- into
  have hinto : ∀ f ∈ kFiniteFunctions (principalSeries ℝ 2 χ) K2, T f ∈ b.KFinite := by
    intro f hf
    have := Submodule.span_induction
      (p := fun f _ => ContMDiff (matrixModel ℝ 2) 𝓘(ℝ, ℂ) ∞ f ∧ T f ∈ b.KFinite)
      (fun x hx => by
        obtain ⟨j, rfl⟩ := hx
        exact ⟨contMDiff_hiP t m j, hTP j⟩)
      ⟨contMDiff_const, by rw [hT.map_zero]; exact zero_mem _⟩
      (fun x y _ _ hx hy => ⟨hx.1.add hy.1, by
        rw [hT.map_add hx.1 hy.1]
        exact add_mem hx.2 hy.2⟩)
      (fun a x _ hx => ⟨contMDiff_smul hx.1 a, by
        rw [hT.map_smul hx.1]
        exact b.KFinite.smul_mem a hx.2⟩)
      (hspan f hf)
    exact this.2
  -- onto, by irreducibility
  let L : kFiniteFunctions (principalSeries ℝ 2 χ) K2 →ₗ[ℂ] b.KFinite :=
    { toFun := fun f => ⟨T f, hinto f f.2⟩
      map_add' := fun f₁ f₂ => Subtype.ext (hT.map_add (hsmoothPS _ f₁.2) (hsmoothPS _ f₂.2))
      map_smul' := fun a f => Subtype.ext (hT.map_smul (hsmoothPS _ f.2) a) }
  have hstabK : ∀ (k : Matrix.unitaryGroup (Fin 2) ℝ), ∀ w ∈ LinearMap.range L,
      b.gkRep k w ∈ LinearMap.range L := by
    rintro k _ ⟨f, rfl⟩
    refine ⟨principalSeriesRep ℝ 2 χ k f, Subtype.ext ?_⟩
    show T (Whittaker.rightTranslation ℂ GL2 (Unitary.toUnits k) f) =
      Whittaker.rightTranslation ℂ GL2 (Unitary.toUnits k) (T f)
    exact hRT _ _
  have hstabL : ∀ (X : ℂ ⊗[ℝ] M2), ∀ w ∈ LinearMap.range L,
      b.gkLie X w ∈ LinearMap.range L := by
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul z Y =>
      rintro _ ⟨f, rfl⟩
      refine ⟨z • principalSeriesLie ℝ 2 χ (1 ⊗ₜ Y) f, ?_⟩
      have e1 : ((L (z • principalSeriesLie ℝ 2 χ (1 ⊗ₜ Y) f) : b.KFinite) : GL2 → ℂ) =
          z • T (rightDerivative (matrixModel ℝ 2) Y f) := by
        rw [map_smul, Submodule.coe_smul]
        show z • T ((principalSeriesLie ℝ 2 χ (1 ⊗ₜ Y) f : _) : GL2 → ℂ) = _
        rw [principalSeriesLie_one_tmul_apply_coe]
      have e2 : ((b.gkLie (z ⊗ₜ Y) (L f) : b.KFinite) : GL2 → ℂ) =
          z • rightDerivative (matrixModel ℝ 2) Y (T f) := by
        rw [Block.gkLie, kFiniteLie_tmul, LinearMap.smul_apply, Submodule.coe_smul,
          kFiniteDerivative_apply_coe]
        rfl
      exact Subtype.ext (by rw [e1, e2, hT.deriv _ (hsmoothPS _ f.2)])
    | add x y hx hy =>
      intro w hw
      rw [map_add, LinearMap.add_apply]
      exact add_mem (hx w hw) (hy w hw)
  rcases hirr.1.2 (LinearMap.range L) hstabK hstabL with h | h
  · exfalso
    apply hφ0
    have hmemP : (⟨φ, hφ⟩ : b.KFinite) ∈ LinearMap.range L :=
      ⟨⟨hiP t m m, hPK m⟩, Subtype.ext hPm⟩
    rw [h] at hmemP
    exact congrArg Subtype.val ((Submodule.mem_bot ℂ).mp hmemP)
  · refine ⟨r, D, c, ν, hν, hD, hinto, fun f hf => ?_⟩
    have hmem : (⟨f, hf⟩ : b.KFinite) ∈ LinearMap.range L := by
      rw [h]
      exact Submodule.mem_top
    obtain ⟨f', hf'⟩ := hmem
    exact ⟨f', f'.2, congrArg Subtype.val hf'⟩

/-! ## Discrete series blocks from their Langlands parameter -/

/-- Each `psChar d i` is a continuous character of `ℝ^×`: the characters `cLow d`, `cHigh d`
at positions `0`, `1`, and the trivial character beyond. -/
theorem psChar_isCharacter (d : ComplexCharacterData) (i : ℕ) :
    Continuous (psChar d i) ∧ psChar d i 1 = 1 ∧
      ∀ a b, psChar d i (a * b) = psChar d i a * psChar d i b := by
  have key : ∀ c : RealCharacterData, Continuous (fun x : ℝˣ => (c.character x : ℂ)) ∧
      (c.character 1 : ℂ) = 1 ∧
      ∀ a b : ℝˣ, (c.character (a * b) : ℂ) = c.character a * c.character b :=
    fun c => ⟨Units.continuous_val.comp (map_continuous c.character), by simp,
      fun a b => by simp⟩
  rcases i with _ | _ | i
  · exact key _
  · exact key _
  · exact ⟨continuous_const, rfl, fun _ _ => (mul_one 1).symm⟩

/-- An irreducible admissible block of `GL_2(ℝ)` whose Langlands parameter is the real
induction block of `d` is the image of the `K`-finite principal series of
`(cLow d, cHigh d)` under a distribution transform with finite measures and skew-symmetric
letters. -/
theorem real_discreteBlock_distributionQuotient {b : Block ℝ 2}
    (hirr : b.IsIrreducibleAdmissible) {d : ComplexCharacterData}
    (hp : IsRealLanglandsParameter b [RealBlock.induced d]) :
    letI : MeasurableSpace K2 := borel _
    ∃ (r : ℕ) (D : Fin r → List M2) (c : Fin r → ℂ) (ν : Fin r → Measure K2),
      (∀ j, IsFiniteMeasure (ν j)) ∧ (∀ j, ∀ X ∈ D j, X.conjTranspose = -X) ∧
      (∀ f ∈ kFiniteFunctions (principalSeries ℝ 2 (psChar d)) K2,
        distributionTransform ℝ D c ν f ∈ b.KFinite) ∧
      ∀ f ∈ b.KFinite, ∃ f' ∈ kFiniteFunctions (principalSeries ℝ 2 (psChar d)) K2,
        distributionTransform ℝ D c ν f' = f := by
  obtain ⟨hr, -, hpos, A, hA0, hA⟩ := hp
  have hm : 0 < d.weight.natAbs := Int.natAbs_pos.mpr (hpos d (by simp)).ne'
  let E : kFiniteFunctions (realStandardModule 2 [RealBlock.induced d]) K2 :=
    ⟨lowestVector d.exponent (d.weight.natAbs + 1),
      Submodule.mem_inf.mpr ⟨lowestVector_mem_realStandardModule d _ rfl, by
        rw [lowestVector_eq_weightVector]
        exact weightVector_mem_kFiniteVectors _ _ _ _⟩⟩
  have hsrc := realTemperedStandardIrreducible 2 [RealBlock.induced d] hr (by simp)
  have hAinj : Function.Injective A := by
    rcases hsrc.2 _ hA.isGKSubmodule_ker.1 hA.isGKSubmodule_ker.2 with h | h
    · exact LinearMap.ker_eq_bot.mp h
    · exact False.elim (hA0 (LinearMap.ker_eq_top.mp h))
  have hE0 : E ≠ 0 := by
    intro h
    have h1 := congrArg (fun v : kFiniteFunctions
      (realStandardModule 2 [RealBlock.induced d]) K2 => (v : GL2 → ℂ) 1) h
    change lowestVector d.exponent (d.weight.natAbs + 1) 1 = 0 at h1
    rw [lowestVector_eq_weightVector, GLTwoWeightVectors.weightVector_one] at h1
    exact one_ne_zero h1
  have hφ0 : ((A E : b.KFinite) : GL2 → ℂ) ≠ 0 := by
    intro h
    apply hE0
    apply hAinj
    rw [map_zero]
    exact Subtype.ext h
  have hder : ∀ X : M2, ∃ hf, ((A ⟨rightDerivative (matrixModel ℝ 2) X (E : GL2 → ℂ), hf⟩ :
      b.KFinite) : GL2 → ℂ) = rightDerivative (matrixModel ℝ 2) X (A E : GL2 → ℂ) := by
    intro X
    obtain ⟨hf, h⟩ := hA.2 X E
    refine ⟨hf, ?_⟩
    rw [h, Block.gkLie, kFiniteLie_one_tmul_apply_coe]
  have hholo : IsHoloEigen (2 * d.exponent + ((d.weight.natAbs + 1 : ℕ) : ℂ))
      (A E : GL2 → ℂ) := by
    obtain ⟨h11, e11'⟩ := hder e11
    obtain ⟨h12, e12'⟩ := hder e12
    have hE : (2 : ℂ) • (⟨_, h11⟩ : kFiniteFunctions
        (realStandardModule 2 [RealBlock.induced d]) K2) + (2 * I) • ⟨_, h12⟩ =
        (2 * d.exponent + ((d.weight.natAbs + 1 : ℕ) : ℂ)) • E := by
      apply Subtype.ext
      funext g
      exact isHoloEigen_lowestVector d.exponent (d.weight.natAbs + 1) g
    intro g
    have h := congrArg (fun v : b.KFinite => (v : GL2 → ℂ) g) (congrArg A hE)
    simp only [map_add, map_smul, Submodule.coe_add, Submodule.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, e11', e12'] at h
    exact h
  have hcent : ∀ g, rightDerivative (matrixModel ℝ 2) 1 (A E : GL2 → ℂ) g =
      2 * d.exponent * (A E : GL2 → ℂ) g := by
    obtain ⟨h1, e1⟩ := hder 1
    have hE1 : (⟨_, h1⟩ : kFiniteFunctions (realStandardModule 2 [RealBlock.induced d]) K2) =
        (2 * d.exponent) • E :=
      Subtype.ext (funext fun g =>
        rightDerivative_one_lowestVector d.exponent (d.weight.natAbs + 1) g)
    intro g
    rw [← e1, hE1, map_smul]
    rfl
  have hrot : ∀ g θ, (A E : GL2 → ℂ) (g * blockRotation 2 0 θ) =
      Complex.exp (((d.weight.natAbs + 1 : ℕ) : ℂ) * θ * I) * (A E : GL2 → ℂ) g := by
    intro g θ
    obtain ⟨hf, h⟩ := hA.1 ⟨blockRotation 2 0 θ, blockRotation_mem_unitaryCompact 2 0 θ⟩ E
    have hE : (⟨_, hf⟩ : kFiniteFunctions (realStandardModule 2 [RealBlock.induced d]) K2) =
        Complex.exp (((d.weight.natAbs + 1 : ℕ) : ℂ) * θ * I) • E :=
      Subtype.ext (funext fun g' => lowestVector_mul_rot _ _ θ g')
    rw [hE, map_smul] at h
    have h2 := congrArg (fun v : b.KFinite => (v : GL2 → ℂ) g) h
    have hu : Unitary.toUnits (⟨((blockRotation 2 0 θ : GL2) : M2),
        blockRotation_mem_unitaryCompact 2 0 θ⟩ : Matrix.unitaryGroup (Fin 2) ℝ) =
        blockRotation 2 0 θ := Units.ext rfl
    change Complex.exp _ * (A E : GL2 → ℂ) g =
      (A E : GL2 → ℂ) (g * Unitary.toUnits (⟨((blockRotation 2 0 θ : GL2) : M2),
        blockRotation_mem_unitaryCompact 2 0 θ⟩ : Matrix.unitaryGroup (Fin 2) ℝ)) at h2
    rw [hu] at h2
    exact h2.symm
  exact realization_of_lowestVector b hirr (psChar d) d.exponent d.weight.natAbs hm
    (fun f hf => mem_span_psVector d hf) (psVector_mem_kFiniteFunctions d) (A E).2 hφ0
    hholo hcent hrot

end Langlands.NormalizedIntertwining.Archimedean.GLTwoDiscreteRealization
