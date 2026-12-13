import Langlands.BaseChange.Unitary.PrincipalSeriesCellAction
import Langlands.BaseChange.Unitary.PrincipalSeriesLevelExtension
import Langlands.BaseChange.Unitary.PrincipalSeriesFixedLine
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixSteps

/-! # The standard intertwining operator in the convergence cone -/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

attribute [local instance] subgroupMeasurableSpace

open Langlands.Group.RelativeWeyl Langlands.ClosedSemidirect

namespace BorelData

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {B : BorelData G} (hB : B.IsIwasawa)
  (n : B.WeylRepresentative) (χ : B.UnramifiedCharacter)

/-- The integrand for a general section. -/
def standardIntegrand (f : B.principalSeries χ) (g : G) (x : B.intertwiningRadical n) : ℂ :=
  B.eval χ f ((n.element : G)⁻¹ * x * g)

theorem continuous_standardIntegrand (f : B.principalSeries χ) (g : G) :
    Continuous (standardIntegrand n χ f g) := by
  have hf : IsLocallyConstant (B.eval χ f) := Induction.eval_isLocallyConstant _ _ f
  exact hf.continuous.comp ((continuous_const.mul continuous_subtype_val).mul continuous_const)

include hB in
theorem IsIwasawa.norm_eval_le_spherical (f : B.principalSeries χ) :
    ∃ C : ℝ, ∀ g, ‖B.eval χ f g‖ ≤ C * ‖B.eval χ (hB.sphericalVector χ) g‖ := by
  have hf : IsLocallyConstant (B.eval χ f) := Induction.eval_isLocallyConstant _ _ f
  obtain ⟨C, hC⟩ := B.level.isCompact.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨C, fun g => ?_⟩
  obtain ⟨k, hk, hp⟩ := hB.exists_mul_mem g
  let p : B.borel.P := ⟨g * k, hp⟩
  rw [show g = (p : G) * k⁻¹ from (mul_inv_cancel_right _ _).symm, eval_borel_mul,
    hB.eval_sphericalVector_mul_borel χ p (inv_mem hk), norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ (inv_mem hk)) (norm_nonneg _)

variable {hB n χ} {c : ℂ}

theorem IsIwasawa.HasSphericalIntegral.integrable_standardIntegrand
    (h : hB.HasSphericalIntegral n χ c) (f : B.principalSeries χ) (g : G) :
    Integrable (standardIntegrand n χ f g) (radicalHaar n) := by
  obtain ⟨C, hC⟩ := hB.norm_eval_le_spherical χ f
  exact ((h g).1.norm.const_mul C).mono' (continuous_standardIntegrand n χ f g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => hC _)

variable (n χ)

/-- The standard integral, evaluated at `g`. -/
def standardIntegral (f : B.principalSeries χ) (g : G) : ℂ :=
  ∫ x, standardIntegrand n χ f g x ∂radicalHaar n

variable [SecondCountableTopology G]
  (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
  (hd : ∃ e : B.cellRadical n.element × B.intertwiningRadical n ≃ₜ B.borel.U,
    ∀ p, (e p : G) = p.1 * (p.2 : G)⁻¹)
  (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
  (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj n.element m) : ℂ) *
    (((B.radicalModulus hMop n m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m)

include hlim hd in
theorem standardIntegral_unipotent (f : B.principalSeries χ) (u : B.borel.U) (g : G) :
    standardIntegral n χ f (u * g) = standardIntegral n χ f g := by
  obtain ⟨e, he⟩ := hd
  have hA := B.isClosed_cellRadical (n.element : G)
  have hC := B.isClosed_intertwiningRadical n
  have hu := Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ B.borel.closed_U hlim
  have ha := Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ hA
    (Aubert.General.IntegralIdentification.isLimitOfCompactSubgroups_of_le
      (fun _ hx => hx.1) hA hlim)
  have hc := Aubert.General.isUnimodularModulus_of_isLimitOfCompactSubgroups _ hC
    (Aubert.General.IntegralIdentification.isLimitOfCompactSubgroups_of_le
      (fun _ hx => hx.1) hC hlim)
  have hm := measurePreserving_cellAction B.level hA hC B.borel.closed_U hu ha hc e he u
  have hfun : standardIntegrand n χ f (u * g) = standardIntegrand n χ f g ∘ cellAction e u := by
    funext x
    obtain ⟨a, h⟩ := exists_mul_cellAction e he u x
    have ha' := ((B.mem_cellRadical _ _).mp a.property).2
    have hkey : (n.element : G)⁻¹ * x * (u * g) = (B.borel.sectionU ⟨_, ha'⟩ : G) *
        ((n.element : G)⁻¹ * cellAction e u x * g) := by
      rw [Triple.sectionU_val, mul_assoc (n.element : G)⁻¹, ← mul_assoc (x : G), h]
      group
    simp only [Function.comp_apply, standardIntegrand]
    rw [hkey, eval_borel_mul, Triple.projection_sectionU, map_one, Units.val_one, one_mul]
  unfold standardIntegral
  simp only [hfun, Function.comp_apply]
  rw [← integral_map hm.measurable.aemeasurable
    (continuous_standardIntegrand n χ f g).aestronglyMeasurable, hm.map_eq]

include hδ in
omit [SecondCountableTopology G] in
theorem standardIntegral_torus (f : B.principalSeries χ) (m : B.borel.M) (g : G) :
    standardIntegral n χ f (m * g) = (sphericalCharacter (n.translate χ) m : ℂ) *
      standardIntegral n χ f g := by
  have := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical n)
  let t : Subgroup.normalizer (B.intertwiningRadical n : Set G) :=
    ⟨m, le_normalizer_intertwiningRadical hMop n m.2⟩
  let α := HaarModulus.normalizerConj (B.intertwiningRadical n) t
  have hfun : standardIntegrand n χ f (m * g) = fun x =>
      (sphericalCharacter χ (B.leviConj n.element m) : ℂ) *
        standardIntegrand n χ f g (α.symm x) := by
    funext x
    have key : (n.element : G)⁻¹ * x * ((m : G) * g) =
        (B.borel.sectionM (B.leviConj n.element m) : G) *
          ((n.element : G)⁻¹ * (α.symm x : G) * g) := by
      simp only [Triple.sectionM_val, leviConj_apply, α, t, HaarModulus.normalizerConj_symm_apply]
      group
    simp only [standardIntegrand]
    rw [key, eval_borel_mul, Triple.projection_sectionM]
  have hint := HaarModulus.integral_normalizerConj_symm (B.intertwiningRadical n) t
    (radicalHaar n) (standardIntegrand n χ f g)
  unfold standardIntegral
  rw [hfun, integral_const_mul, hint, NNReal.smul_def, Complex.real_smul, ← mul_assoc]
  congr 1
  have hmod : ((HaarModulus.normalizerCharacter (B.intertwiningRadical n) t : ℝ≥0) : ℝ) =
      ((B.radicalModulus hMop n m : ℝ≥0) : ℝ) := rfl
  have htr : ((n.translate χ).toMonoidHom m : ℂ) = χ.toMonoidHom (B.leviConj n.element m) := by
    change (χ.weylCharacter (QuotientGroup.mk n.element) m : ℂ) = _
    rw [B.weylCharacter_mk χ n.element]
    rfl
  rw [hmod]
  simp only [sphericalCharacter, MonoidHom.mul_apply, Units.val_mul]
  rw [htr, ← hδ m]
  ring

/-- The operator on the full induction defined by the absolutely convergent integral. -/
def standardOperator (h : hB.HasSphericalIntegral n χ c)
    (hlim : Jacquet.Localization.IsLimitOfCompactSubgroups B.borel.U)
    (hd : ∃ e : B.cellRadical n.element × B.intertwiningRadical n ≃ₜ B.borel.U,
      ∀ p, (e p : G) = p.1 * (p.2 : G)⁻¹)
    (hMop : B.borel.M ≤ Subgroup.normalizer (B.opposite : Set G))
    (hδ : ∀ m : B.borel.M, (B.borel.halfModulus (B.leviConj n.element m) : ℂ) *
      (((B.radicalModulus hMop n m : ℝ≥0) : ℝ) : ℂ) = B.borel.halfModulus m) :
    (B.principalSeries χ).representation.IntertwiningMap
      (B.principalSeries (n.translate χ)).representation where
  toFun f := B.principalSeriesFunction (n.translate χ) (standardIntegral n χ f)
    (by
      intro u m g
      rw [mul_assoc, standardIntegral_unipotent n χ hlim hd,
        standardIntegral_torus n χ hMop hδ]
      rfl)
    (B.exists_openSubgroup_eval χ f).choose (by
      intro k hk g
      apply integral_congr_ae
      refine Filter.Eventually.of_forall fun x => ?_
      unfold standardIntegrand
      rw [← mul_assoc, (B.exists_openSubgroup_eval χ f).choose_spec k hk])
  map_add' f j := B.principalSeries_ext fun g => by
    change standardIntegral n χ (f + j) g = standardIntegral n χ f g + standardIntegral n χ j g
    exact integral_add (h.integrable_standardIntegrand f g) (h.integrable_standardIntegrand j g)
  map_smul' z f := B.principalSeries_ext fun g => by
    change standardIntegral n χ (z • f) g = z • standardIntegral n χ f g
    exact integral_smul z (standardIntegrand n χ f g)
  isIntertwining' x := LinearMap.ext fun f => B.principalSeries_ext fun g => by
    change standardIntegral n χ ((B.principalSeries χ).representation x f) g =
      standardIntegral n χ f (g * x)
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    change B.eval χ f (_ * g * x) = B.eval χ f (_ * (g * x))
    rw [mul_assoc]

omit [SecondCountableTopology G] in
theorem IsIwasawa.eq_sphericalVector (hB : B.IsIwasawa) {f : B.principalSeries χ}
    (hf : B.IsStandardSphericalVector χ f) : f = hB.sphericalVector χ := by
  have hv := hB.isStandardSphericalVector_sphericalVector χ
  have hne : hB.sphericalVector χ ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0)
    (hv.2.symm.trans (congrArg (fun z => B.eval χ z 1) h))
  obtain ⟨z, hz⟩ := fixed_eq_smul B.level.openSubgroup (hB.finrank_fixedVectors_principalSeries χ)
    hv.1 hne ⟨f, hf.1⟩
  have he : z * B.eval χ (hB.sphericalVector χ) 1 = B.eval χ f 1 :=
    congrArg (fun y => B.eval χ y 1) hz
  rw [hv.2, hf.2, mul_one] at he
  rw [he, one_smul] at hz
  exact hz.symm

include hlim hd hδ in
theorem exists_standardOperator (hB : B.IsIwasawa) {T : TorusCoordinates B} {R : RootData T}
    (hR : B.SphericalCFunctionStatement R) (hχ : R.InConvergenceCone χ n.classOf)
    (hc : R.c χ n.classOf ≠ 0) :
    ∃ j : (B.principalSeries χ).representation.IntertwiningMap
        (B.principalSeries (n.translate χ)).representation, j (hB.sphericalVector χ) ≠ 0 := by
  obtain ⟨f, f', hf, hf', hj⟩ := hR.2 χ n hχ
  rw [hB.eq_sphericalVector χ hf, hB.eq_sphericalVector _ hf'] at hj
  have h : hB.HasSphericalIntegral n χ (R.c χ n.classOf) := hj
  let j := standardOperator n χ h hlim hd hMop hδ
  refine ⟨j, fun he => hc ?_⟩
  have he' : standardIntegral n χ (hB.sphericalVector χ) 1 = 0 :=
    congrArg (fun z => B.eval (n.translate χ) z 1) he
  have hx : standardIntegral n χ (hB.sphericalVector χ) 1 =
      R.c χ n.classOf * B.eval (n.translate χ) (hB.sphericalVector (n.translate χ)) 1 := (h 1).2
  rw [(hB.isStandardSphericalVector_sphericalVector _).2, mul_one] at hx
  exact hx.symm.trans he'

end BorelData
end Langlands.BaseChange.Unitary.PrincipalSeries
