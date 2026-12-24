import Langlands.Endoscopy.LieKernel.Fourier
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPairingTransport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant

/-! # Inversion, equivariance and changes of additive measure: proof

The theorem `Langlands.Endoscopy.LieKernel.fourier` proves `FourierStatement`.

* `FourierProof.integral_comp_linearEquiv`: for an additive Haar measure `m` on a
  finite-dimensional space over a nonarchimedean local field and a linear automorphism `T`,
  `∫ h (T y) dm(y) = |det T|⁻¹ ∫ h dm`, with the residue-normalized absolute value.
* `FourierProof.selfDualMeasure_change`: if `e'(x, y) = e(x, τ y)` for two self-dual
  bicharacters, the self-dual measure of `e'` is `|det τ|^{1/2}` times that of `e`. The
  scaled measure satisfies Fourier inversion for `e'`
  (`FourierProof.bicharacterFourier_bicharacterFourier_change`), and the self-dual measure is
  unique (`eq_selfDualMeasure_iff`).
* `FourierProof.selfDualChange` and `FourierProof.testFourier` prove the two conjuncts.
-/

noncomputable section

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory Langlands.HarmonicAnalysis
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped _root_.CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
  Langlands.Endoscopy.Weighted.RationalLie Langlands.Endoscopy.LieKernel.Instances NNReal

namespace Langlands.Endoscopy.LieKernel.FourierProof

universe u v

section Smul

variable {V : Type v} [MeasurableSpace V]

/-- The Fourier transform for `c • m` and a bicharacter `e'` with `e'(x, y) = e(τ x, y)` is
`c` times the Fourier transform for `m` and `e`, evaluated at `τ x`. -/
theorem bicharacterFourier_ofReal_smul {e e' : V → V → ℂ} (τ : V → V)
    (hτ : ∀ x y, e' x y = e (τ x) y) (m : Measure V) {c : ℝ} (hc : 0 ≤ c) (φ : V → ℂ) (x : V) :
    bicharacterFourier (ENNReal.ofReal c • m) e' φ x =
      (c : ℂ) * bicharacterFourier m e φ (τ x) := by
  simp only [bicharacterFourier_apply, integral_smul_measure, ENNReal.toReal_ofReal hc,
    Complex.real_smul, hτ]

end Smul

section Linear

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {V : Type v} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  [TopologicalSpace V] [IsModuleTopology F V] [MeasurableSpace V] [BorelSpace V]

/-- Change of variables under a linear automorphism `T`:
`∫ h(T y) dm(y) = |det T|⁻¹ ∫ h dm` for an additive Haar measure `m`. -/
theorem integral_comp_linearEquiv (m : Measure V) [m.IsAddHaarMeasure] (T : V ≃ₗ[F] V)
    (h : V → ℂ) :
    ∫ y, h (T y) ∂m =
      ((LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det T : F))⁻¹ : ℂ) *
        ∫ y, h y ∂m := by
  have hT : MeasurableEmbedding (T : V → V) :=
    (linearEquivToContinuousAddEquiv T).toHomeomorph.measurableEmbedding
  rw [← hT.integral_map, map_linearEquiv_addHaar, integral_smul_nnreal_measure, NNReal.smul_def,
    Complex.real_smul, NNReal.coe_inv,
    HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue, Complex.ofReal_inv]

/-- **Change of bicharacter.** If `e'(x, y) = e(x, τ y)` for symmetric bicharacters and a
Haar measure `m` satisfies Fourier inversion for `e`, then `|det τ|^{1/2} m` satisfies
Fourier inversion for `e'`. -/
theorem bicharacterFourier_bicharacterFourier_change {e e' : V → V → ℂ}
    (he : ∀ x y, e x y = e y x) (he' : ∀ x y, e' x y = e' y x) (τ : V ≃ₗ[F] V)
    (hτ : ∀ x y, e' x y = e x (τ y)) (m : Measure V) [m.IsAddHaarMeasure]
    (hinv : ∀ φ ∈ schwartzBruhatSubmodule V, ∀ x,
      bicharacterFourier m e (bicharacterFourier m e φ) x = φ (-x)) :
    ∀ φ ∈ schwartzBruhatSubmodule V, ∀ x,
      bicharacterFourier
          (ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
            (LinearEquiv.det τ : F))) • m) e'
          (bicharacterFourier
            (ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
              (LinearEquiv.det τ : F))) • m) e' φ) x = φ (-x) := by
  intro φ hφ x
  set d : ℝ := LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det τ : F) with hd_def
  have hd : 0 < d := AbsoluteValue.pos _ (Units.ne_zero _)
  have hc : 0 ≤ Real.sqrt d := Real.sqrt_nonneg d
  have hcc : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd.le
  have hadj (x y : V) : e x (τ y) = e (τ x) y := by
    rw [← hτ, he', hτ, he]
  have hadj' (x y : V) : e' x y = e (τ x) y := by rw [hτ, hadj]
  rw [bicharacterFourier_ofReal_smul τ hadj' m hc]
  have h1 : bicharacterFourier m e (bicharacterFourier (ENNReal.ofReal (Real.sqrt d) • m) e' φ)
      (τ x) = (Real.sqrt d : ℂ) * ((d⁻¹ : ℝ) : ℂ) *
        bicharacterFourier m e (bicharacterFourier m e φ) x := by
    rw [bicharacterFourier_apply]
    calc ∫ y, e (τ x) y * bicharacterFourier (ENNReal.ofReal (Real.sqrt d) • m) e' φ y ∂m
        = ∫ y, (Real.sqrt d : ℂ) *
            (fun z => e x z * bicharacterFourier m e φ z) (τ y) ∂m := by
          congr 1
          funext y
          rw [bicharacterFourier_ofReal_smul τ hadj' m hc, ← hadj]
          ring
      _ = (Real.sqrt d : ℂ) * ∫ y, (fun z => e x z * bicharacterFourier m e φ z) (τ y) ∂m :=
          integral_const_mul _ _
      _ = _ := by
          rw [integral_comp_linearEquiv m τ (fun z => e x z * bicharacterFourier m e φ z),
            ← hd_def, bicharacterFourier_apply,
            Complex.ofReal_inv]
          ring
  rw [h1, hinv φ hφ x]
  have hd0 : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  have key : (Real.sqrt d : ℂ) * ((Real.sqrt d : ℂ) * ((d⁻¹ : ℝ) : ℂ)) = 1 := by
    rw [← mul_assoc, ← Complex.ofReal_mul, hcc, Complex.ofReal_inv, mul_inv_cancel₀ hd0]
  rw [← mul_assoc, key, one_mul]

/-- **The self-dual measure under a change of bicharacter.** If `e'(x, y) = e(x, τ y)` for
two self-dual bicharacters, then `de' = |det τ|^{1/2} de`. -/
theorem selfDualMeasure_change
    [IsTopologicalAddGroup V] [LocallyCompactSpace V] [SecondCountableTopology V]
    [CompactOpenExhaustion V] {e e' : V → V → ℂ}
    (he : IsSelfDualBicharacter e) (he' : IsSelfDualBicharacter e') (τ : V ≃ₗ[F] V)
    (hτ : ∀ x y, e' x y = e x (τ y)) :
    selfDualMeasure e' =
      ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (LinearEquiv.det τ : F))) • selfDualMeasure e := by
  have := isAddHaarMeasure_selfDualMeasure he
  have hd : 0 < Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearEquiv.det τ : F)) :=
    Real.sqrt_pos.mpr (AbsoluteValue.pos _ (Units.ne_zero _))
  have : (ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
      (LinearEquiv.det τ : F))) • selfDualMeasure e).IsAddHaarMeasure :=
    Measure.IsAddHaarMeasure.smul _ (by simpa using hd) ENNReal.ofReal_ne_top
  exact ((eq_selfDualMeasure_iff he' _).mp
    (bicharacterFourier_bicharacterFourier_change he.symm he'.symm τ hτ _
      fun φ hφ x => bicharacterFourier_bicharacterFourier_selfDualMeasure he hφ x)).symm

end Linear

/-- `SelfDualChangeStatement`: the square-root determinant formula for pairings. -/
theorem selfDualChange : SelfDualChangeStatement.{u} := by
  intro F _ _ _ _ _ V _ _ _ _ _ _ _ ψ ψ' B B' hB hBn hB' hB'n τ hτ
  have := IsModuleTopology.isTopologicalAddGroup F V
  have := locallyCompactSpace_of_finiteDimensional F V
  have := secondCountableTopology_of_finiteDimensional F V
  have := compactOpenExhaustion_of_finiteDimensional F V
  exact selfDualMeasure_change (isSelfDualBicharacter_pairingCharacter ψ hB hBn)
    (isSelfDualBicharacter_pairingCharacter ψ' hB' hB'n) τ hτ

/-- `TestFourierStatement`: the Haar property, the pointwise integral, inversion, scalar
dilation, adjoint transport and change of pairing for the Fourier transform of kernel data. -/
theorem testFourier : TestFourierStatement.{u} := by
  intro F _ _ _ _ _ G _ _ ψ P
  have := IsModuleTopology.isTopologicalAddGroup F (Space G)
  have := locallyCompactSpace_of_finiteDimensional F (Space G)
  have := secondCountableTopology_of_finiteDimensional F (Space G)
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have he := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  have hdx : P.dx.IsAddHaarMeasure := isAddHaarMeasure_selfDualMeasure he
  have hhat (f : SchwartzBruhat (Space G)) (x : Space G) :
      (P.hat f).val x = ∫ y, ψ.complex (P.pairing.form x y) * f.val y ∂P.dx := rfl
  refine ⟨hdx, fun f x => ?_, fun f x => ?_, fun s f => ?_, fun g => ?_,
    fun ψ' Q τ hτ f x => ?_⟩
  · rw [hhat]
    congr 1
    funext y
    rw [P.pairing.symmetric.eq x y]
  · exact bicharacterFourier_bicharacterFourier_selfDualMeasure he f.2 x
  · let S : Space G ≃ₗ[F] Space G := LinearEquiv.smulOfUnit s
    have hS : (S : Space G →ₗ[F] Space G) = (s : F) • LinearMap.id :=
      LinearMap.ext fun y => Units.smul_def s y
    have hdet : LinearEquiv.det S = s ^ Module.finrank F (Space G) := by
      apply Units.ext
      rw [LinearEquiv.coe_det, hS, LinearMap.det_smul, LinearMap.det_id, mul_one,
        Units.val_pow_eq_pow_val]
    refine ⟨Hecke.TestFunction.pullback (linearEquivToContinuousAddEquiv S.symm).toHomeomorph f,
      fun x => rfl, fun x => ?_⟩
    have key := integral_comp_linearEquiv P.dx S
      (fun y => ψ.complex (P.pairing.form x y) * f.val (s⁻¹ • y))
    rw [hdet, Units.val_pow_eq_pow_val, map_pow, Complex.ofReal_pow] at key
    have hz (z : Space G) : ψ.complex (P.pairing.form x (S z)) * f.val (s⁻¹ • S z) =
        ψ.complex (P.pairing.form (s • x) z) * f.val z := by
      change ψ.complex (P.pairing.form x (s • z)) * f.val (s⁻¹ • s • z) = _
      rw [inv_smul_smul, Units.smul_def, Units.smul_def, LinearMap.map_smul₂, LinearMap.map_smul]
    simp only [hz] at key
    have hne : (LocalField.residueNormalizedAbsoluteValue F (s : F) : ℂ) ^
        Module.finrank F (Space G) ≠ 0 :=
      pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ (Units.ne_zero s)).ne')
    rw [hhat, hhat]
    change ∫ y, ψ.complex (P.pairing.form x y) * f.val (s⁻¹ • y) ∂P.dx = _
    rw [key, mul_inv_cancel_left₀ hne]
  · let A : Space G ≃ₗ[F] Space G := (conjugation G g).toLinearEquiv
    have hmap : P.dx.map (fun x => g • x) = P.dx :=
      map_selfDualMeasure_pairing_of_modulus_eq_one ψ P.pairing.form P.pairing.form
        P.pairing.symmetric P.pairing.symmetric P.pairing.nonsingular P.pairing.nonsingular A
        (LinearEquiv.refl F _) (fun x y => P.pairing.invariant g x y)
        (by rw [LinearEquiv.det_refl, map_one])
    refine ⟨hmap, fun f => ⟨Hecke.TestFunction.pullback
      (linearEquivToContinuousAddEquiv A.symm).toHomeomorph f, fun x => rfl, fun x => ?_⟩⟩
    have hA : MeasurableEmbedding (fun x : Space G => g • x) :=
      (linearEquivToContinuousAddEquiv A).toHomeomorph.measurableEmbedding
    rw [hhat, hhat]
    conv_lhs => rw [← hmap]
    rw [hA.integral_map]
    congr 1
    funext z
    change ψ.complex (P.pairing.form x (g • z)) * f.val (g⁻¹ • g • z) =
      ψ.complex (P.pairing.form (g⁻¹ • x) z) * f.val z
    rw [inv_smul_smul, ← P.pairing.invariant g (g⁻¹ • x) z, smul_inv_smul]
  · have hQ : Q.dx = ENNReal.ofReal (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F
        (LinearEquiv.det τ : F))) • P.dx :=
      selfDualChange ψ ψ' P.pairing.form Q.pairing.form P.pairing.symmetric
        P.pairing.nonsingular Q.pairing.symmetric Q.pairing.nonsingular τ hτ
    have hadj (x y : Space G) : pairingCharacter ψ' Q.pairing.form x y =
        pairingCharacter ψ P.pairing.form (τ x) y := by
      change ψ'.complex (Q.pairing.form x y) = ψ.complex (P.pairing.form (τ x) y)
      rw [Q.pairing.symmetric.eq x y, hτ, P.pairing.symmetric.eq]
    change bicharacterFourier Q.dx (pairingCharacter ψ' Q.pairing.form) f x = _
    rw [hQ, bicharacterFourier_ofReal_smul τ hadj P.dx (Real.sqrt_nonneg _)]
    rfl

end Langlands.Endoscopy.LieKernel.FourierProof

namespace Langlands.Endoscopy.LieKernel

universe u

/-- **Fourier transforms on rational Lie algebra tests.** The self-dual measure changes by
the square root of the modulus of `det τ` under a change of bicharacter, and the Fourier
transform of kernel data satisfies inversion, dilation, adjoint transport and the change
of pairing. -/
theorem fourier : FourierStatement.{u} :=
  ⟨FourierProof.selfDualChange, FourierProof.testFourier⟩

end Langlands.Endoscopy.LieKernel
