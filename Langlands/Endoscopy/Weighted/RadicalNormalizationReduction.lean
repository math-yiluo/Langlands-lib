import Langlands.Endoscopy.Weighted.RadicalNormalization
import Langlands.Endoscopy.Weighted.LeviDiscriminantProof

/-! # The opposite discriminant and the radical Jacobian

This file proves `OppositeDeterminantStatement` and derives
`RadicalIntegralStatement` and `RadicalNormalizationStatement` from
`RadicalChangeStatement`. -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

open Langlands.Endoscopy.Weighted.LeviDiscriminant

universe t v w l

namespace RadicalNormalization

variable {F : Type*} [Field F]

/-- The determinant of `1 - N` is one for a nilpotent endomorphism `N`. -/
theorem det_one_sub_of_isNilpotent {V : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {N : Module.End F V} (hN : IsNilpotent N) :
    LinearMap.det (1 - N) = 1 := by
  have h := LinearMap.eval_charpoly N 1
  rw [hN.charpoly_eq_X_pow_finrank, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    map_one] at h
  exact h.symm

/-- Multiplying `T` by a commuting unipotent operator does not change
`det (1 - T)` when `1 - T` is invertible. -/
theorem det_one_sub_mul {V : Type*} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T U : Module.End F V) (hUT : Commute U T) (hU : IsNilpotent (U - 1))
    (hT : LinearMap.det (1 - T) ≠ 0) :
    LinearMap.det (1 - U * T) = LinearMap.det (1 - T) := by
  have hD : IsUnit (1 - T) :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT)
  set N : Module.End F V := (U - 1) * T with hNdef
  have hTU : Commute T (U - 1) := hUT.symm.sub_right (Commute.one_right T)
  have hN : IsNilpotent N := hTU.symm.isNilpotent_mul_right hU
  have hDN : Commute (1 - T) N :=
    Commute.mul_right ((Commute.one_left (U - 1)).sub_left hTU)
      ((Commute.one_left T).sub_left (Commute.refl T))
  have hDN' : Commute (↑hD.unit⁻¹ : Module.End F V) N := by
    refine Commute.units_inv_left ?_
    rw [hD.unit_spec]
    exact hDN
  have hM : IsNilpotent ((↑hD.unit⁻¹ : Module.End F V) * N) := hDN'.isNilpotent_mul_left hN
  have hfac : 1 - U * T = (1 - T) * (1 - (↑hD.unit⁻¹ : Module.End F V) * N) := by
    rw [mul_sub, mul_one, ← mul_assoc, hD.mul_val_inv, one_mul, hNdef]
    noncomm_ring
  rw [hfac, map_mul, det_one_sub_of_isNilpotent hM, mul_one]

/-- The determinant modulo the kernel of the zero endomorphism is one. -/
theorem detModuloKernel_zero {L : Type*} [AddCommGroup L] [Module F L] :
    detModuloKernel (0 : Module.End F L) = 1 := by
  have : Subsingleton (L ⧸ LinearMap.ker (0 : Module.End F L)) :=
    Submodule.Quotient.subsingleton_iff.mpr LinearMap.ker_zero
  exact LinearMap.det_eq_one_of_subsingleton _

/-- On the opposite space, written in dual coordinates, `1 - T^*` is the
transpose of `1 - T`. -/
theorem one_sub_dualMap {V : Type*} [AddCommGroup V] [Module F V] (T : V ≃ₗ[F] V) :
    (1 - T.dualMap.toLinearMap : Module.End F (Module.Dual F V)) =
      (1 - T.toLinearMap).dualMap := by
  ext y x
  simp [LinearEquiv.dualMap_apply, LinearMap.dualMap_apply]

/-- `1 - T⁻¹ = -T⁻¹ (1 - T)`. -/
theorem one_sub_symm {V : Type*} [AddCommGroup V] [Module F V] (T : V ≃ₗ[F] V) :
    (1 - T.symm.toLinearMap : Module.End F V) =
      (-1 : F) • (T.symm.toLinearMap * (1 - T.toLinearMap)) := by
  ext x
  simp

/-- The twisted discriminant of an automorphism acting by `1 ⊕ T⁻¹ ⊕ T^*`. -/
theorem twistedDiscriminant_opposite {V L W : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    [AddCommGroup W] [Module F W] (T : V ≃ₗ[F] V) (hT : LinearMap.det (1 - T.toLinearMap) ≠ 0)
    (e : (L × (V × Module.Dual F V)) ≃ₗ[F] W) (σ : W ≃ₗ[F] W)
    (hσ : ∀ m x y, σ (e (m, x, y)) = e (m, T.symm x, T.dualMap y)) :
    twistedDiscriminant F σ = (-1) ^ Module.finrank F V * LinearMap.det T.symm.toLinearMap *
      LinearMap.det (1 - T.toLinearMap) ^ 2 := by
  set C₁ : Module.End F V := 1 - T.symm.toLinearMap with hC₁
  set C₂ : Module.End F (Module.Dual F V) := 1 - T.dualMap.toLinearMap with hC₂
  set A : Module.End F (L × (V × Module.Dual F V)) := (0 : Module.End F L).prodMap
    (C₁.prodMap C₂) with hA
  have hconj : (1 - σ.toLinearMap : Module.End F W) =
      (e : _ →ₗ[F] W) ∘ₗ A ∘ₗ (e.symm : W →ₗ[F] _) := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨⟨m, x, y⟩, rfl⟩ := e.surjective w
    simp only [LinearMap.sub_apply, Module.End.one_apply, LinearEquiv.coe_coe, hσ,
      LinearMap.comp_apply, LinearEquiv.symm_apply_apply, hA, LinearMap.prodMap_apply,
      LinearMap.zero_apply, hC₁, hC₂]
    rw [← map_sub]
    congr 1
    ext <;> simp
  have hdet₁ : LinearMap.det C₁ = (-1) ^ Module.finrank F V * LinearMap.det T.symm.toLinearMap *
      LinearMap.det (1 - T.toLinearMap) := by
    rw [hC₁, one_sub_symm, LinearMap.det_smul, map_mul, mul_assoc]
  have hdet₂ : LinearMap.det C₂ = LinearMap.det (1 - T.toLinearMap) := by
    rw [hC₂, one_sub_dualMap, LinearMap.det_dualMap]
  have hdetC : LinearMap.det (C₁.prodMap C₂) = (-1) ^ Module.finrank F V *
      LinearMap.det T.symm.toLinearMap * LinearMap.det (1 - T.toLinearMap) ^ 2 := by
    rw [LinearMap.det_prodMap, hdet₁, hdet₂]
    ring
  have hinj : Function.Injective (C₁.prodMap C₂) := by
    refine ((Module.End.isUnit_iff _).mp ((LinearMap.isUnit_iff_isUnit_det _).mpr ?_)).1
    rw [hdetC]
    exact isUnit_iff_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr
      one_ne_zero)) (LinearEquiv.isUnit_det' T.symm).ne_zero) (pow_ne_zero _ hT))
  change detModuloKernel (1 - σ.toLinearMap) = _
  rw [hconj, detModuloKernel_conj, hA, detModuloKernel_prodMap _ _ hinj, detModuloKernel_zero,
    one_mul, hdetC]

/-- The square-root discriminant factor of an automorphism acting by
`1 ⊕ T⁻¹ ⊕ T^*`. -/
theorem twistedDiscriminantFactor_opposite {V L W : Type*} [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] [AddCommGroup L] [Module F L] [FiniteDimensional F L]
    [AddCommGroup W] [Module F W] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : V ≃ₗ[F] V) (hT : LinearMap.det (1 - T.toLinearMap) ≠ 0)
    (e : (L × (V × Module.Dual F V)) ≃ₗ[F] W) (σ : W ≃ₗ[F] W)
    (hσ : ∀ m x y, σ (e (m, x, y)) = e (m, T.symm x, T.dualMap y)) :
    twistedDiscriminantFactor F σ =
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (LinearMap.det T.symm.toLinearMap)) *
      LocalField.residueNormalizedAbsoluteValue F (LinearMap.det (1 - T.toLinearMap)) := by
  unfold twistedDiscriminantFactor
  rw [twistedDiscriminant_opposite T hT e σ hσ, map_mul, map_mul, map_pow, map_pow,
    AbsoluteValue.map_neg, map_one, one_pow, one_mul, Real.sqrt_mul (AbsoluteValue.nonneg _ _),
    Real.sqrt_sq (AbsoluteValue.nonneg _ _)]

end RadicalNormalization

open RadicalNormalization

/-- `det (1 - U T) = det (1 - T)`, and the square-root discriminant of
`1 ⊕ T⁻¹ ⊕ T^*` is `|det T⁻¹|^{1/2} |det (1 - U T)|`. -/
theorem oppositeDeterminant : OppositeDeterminantStatement.{t,v,w,l} := by
  intro F _ V _ _ _ T U hUT hU hT
  have h1 := det_one_sub_mul T.toLinearMap U hUT hU hT
  refine ⟨h1, ?_⟩
  intro L _ _ _ W _ _ _ e σ hσ _ _ _
  rw [twistedDiscriminantFactor_opposite T hT e σ hσ, h1]

attribute [local instance] radicalTop radicalMeasurable

namespace RadicalNormalization

/-- A change of variables whose image measure is a positive multiple `k⁻¹` of
the measure rescales the integral by `k⁻¹`. -/
theorem integral_of_map_eq_smul {X : Type*} [MeasurableSpace X] {dm : Measure X} {c : X → X}
    (hc : AEMeasurable c dm) {k : ℝ} (hk : 0 < k) (hmap : dm.map c = ENNReal.ofReal k⁻¹ • dm)
    {f g : X → ℂ} (hfg : ∀ᵐ n ∂dm, f n = g (c n)) (hg : Integrable g dm) :
    Integrable f dm ∧ ∫ n, f n ∂dm = (k⁻¹ : ℝ) • ∫ n, g n ∂dm := by
  have hgk : Integrable g (dm.map c) := by
    rw [hmap]
    exact hg.smul_measure ENNReal.ofReal_ne_top
  have hgc : Integrable (g ∘ c) dm :=
    (integrable_map_measure hgk.aestronglyMeasurable hc).mp hgk
  refine ⟨hgc.congr (hfg.mono fun n hn => hn.symm), ?_⟩
  rw [integral_congr_ae hfg, ← integral_map hc hgk.aestronglyMeasurable, hmap,
    integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hk.le)]

/-- Cancel the factor `k` in `(s k) (k⁻¹ J) = s J`. -/
theorem cancel_factor {D s k : ℝ} {I J : ℂ} (hk : k ≠ 0) (hD : D = s * k)
    (hI : I = (k⁻¹ : ℝ) • J) : (D : ℂ) * I = (s : ℂ) * J := by
  subst hD hI
  rw [Complex.real_smul]
  push_cast
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  field_simp

/-- The map `radicalChange` is continuous for the topology on rational points. -/
theorem continuous_radicalChange {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (z : RationalPoint.levi χ) :
    Continuous (radicalChange χ z) := by
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  refine continuous_induced_rng.mpr ?_
  have h : (fun n => ((radicalChange χ z n : RationalPoint.unipotent χ) : rationalPoints G)) =
      fun n : RationalPoint.unipotent χ =>
        (((z⁻¹ : RationalPoint.levi χ) : rationalPoints G) * (n : rationalPoints G) *
          ((z⁻¹ : RationalPoint.levi χ) : rationalPoints G)⁻¹)⁻¹ * (n : rationalPoints G) :=
    rfl
  change Continuous (fun n => ((radicalChange χ z n : RationalPoint.unipotent χ) :
    rationalPoints G))
  rw [h]
  exact ((continuous_const.mul continuous_subtype_val).mul continuous_const).inv.mul
    continuous_subtype_val

/-- `radicalChange` is measurable for the Borel sets of rational points. -/
theorem measurable_radicalChange {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (z : RationalPoint.levi χ) :
    Measurable (radicalChange χ z) := by
  have : BorelSpace (rationalPoints G) := ⟨rfl⟩
  have : BorelSpace (RationalPoint.unipotent χ) :=
    Subtype.borelSpace (RationalPoint.unipotent χ : Set (rationalPoints G))
  exact (continuous_radicalChange χ z).measurable

end RadicalNormalization

/-- The change of variables of `RadicalChangeStatement` at `z = a ξ` and
`A = 1 - U T`, combined with `oppositeDeterminant`, gives the integral formula. -/
theorem radicalIntegral_of_radicalChange (hchange : RadicalChangeStatement.{t}) :
    RadicalIntegralStatement.{t} := by
  intro F _ _ _ _ _ G _ _ _ χ _ a ξ T U hcomm hU hT hTa hUξ L e he du _ f g hfg hg
  have : FiniteDimensional F (RationalLie.Space G) := GroupScheme.Lie.finite_lieKernel_of_smooth G
  have hUT : Commute U T.toLinearMap := by
    refine LinearMap.ext fun v => Subtype.ext ?_
    change ((U (T v) : radicalSpace χ) : RationalLie.Space G) =
      ((T (U v) : radicalSpace χ) : RationalLie.Space G)
    rw [hUξ, hTa, hTa, hUξ, smul_smul, smul_smul, ← mul_inv_rev, ← mul_inv_rev]
    have hc : (a : rationalPoints G) * ξ = ξ * a := congrArg Subtype.val hcomm.eq
    rw [hc]
  obtain ⟨h1, h2⟩ := oppositeDeterminant.{t,t,t,t} F (radicalSpace χ) T U hUT hU hT
  set A : Module.End F (radicalSpace χ) := 1 - U * T.toLinearMap with hAdef
  have hA : ∀ v, (A v : RationalLie.Space G) = (v : RationalLie.Space G) -
      ((a * ξ : RationalPoint.levi χ) : rationalPoints G)⁻¹ • (v : RationalLie.Space G) := by
    intro v
    simp only [hAdef, LinearMap.sub_apply, Module.End.one_apply, Module.End.mul_apply,
      Submodule.coe_sub, LinearEquiv.coe_coe]
    rw [hUξ, hTa, smul_smul, Subgroup.coe_mul, mul_inv_rev]
  have hAdet : LinearMap.det A ≠ 0 := h1 ▸ hT
  obtain ⟨-, hmap⟩ := hchange F G χ (a * ξ) A hA hAdet du
  have hpos : 0 < LocalField.residueNormalizedAbsoluteValue F (LinearMap.det A) :=
    AbsoluteValue.pos _ hAdet
  obtain ⟨hf, hint⟩ := integral_of_map_eq_smul
    (measurable_radicalChange χ (a * ξ)).aemeasurable hpos hmap hfg hg
  refine ⟨hf, ?_⟩
  have hσ : ∀ m x y, (RationalLie.conjugation G a).toLinearEquiv (e (m, x, y)) =
      e (m, T.symm x, T.dualMap y) := fun m x y => he m x y
  exact cancel_factor hpos.ne' (h2 L (RationalLie.Space G) e _ hσ) hint

/-- `RadicalChangeStatement` implies `RadicalNormalizationStatement`. -/
theorem radicalNormalization_of_radicalChange (hchange : RadicalChangeStatement.{t}) :
    RadicalNormalizationStatement.{t,v,w,l} :=
  ⟨oppositeDeterminant, radicalIntegral_of_radicalChange hchange⟩

end Langlands.Endoscopy.Weighted.Unramified
