import Langlands.BaseChange.Unitary.UnramifiedBallSummation
import Langlands.BaseChange.Unitary.UnramifiedLaurentRows
import Langlands.BaseChange.Unitary.UnramifiedSimpleCellIntegral

/-! # Regularization of the simple integral on all sections -/

noncomputable section

open MeasureTheory
open scoped NNReal

namespace Langlands.BaseChange.Unitary.PrincipalSeries

open BorelData LaurentRows
attribute [local instance] subgroupMeasurableSpace

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k] {G : Type u} [Group G] [TopologicalSpace G]
  {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
  [NonarchimedeanGroup G] [LocallyCompactSpace G]

/-- Structural inputs for the simple integral and the compact cell contribution. -/
structure SimpleStep (M : RationalBorelModel k B) (D : RationalRootModel M R)
    (i : Fin R.count) (s : B.WeylRepresentative) : Prop where
  iwasawa : B.IsIwasawa
  fac : UnramifiedBorelIwasawaDecomposition M
  balls : UnramifiedSimpleRootBalls R M D
  moduli : UnramifiedRootModuli R M D
  decomp : UnramifiedRadicalDecomposition R M D
  cell : UnramifiedSimpleCellIntegral R M D
  simple : i ∈ R.simple
  rep : s.classOf = R.reflection i

namespace SimpleStep

variable {M : RationalBorelModel k B} {D : RationalRootModel M R}
  {i : Fin R.count} {s : B.WeylRepresentative} (H : SimpleStep M D i s)

def raw (n : B.WeylRepresentative) (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (x : B.intertwiningRadical n) : ℂ := B.eval χ f ((n.element : G)⁻¹ * x)

/-- Subtract the spherical vector with the prescribed value at the identity. -/
def remainder (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) : B.principalSeries χ :=
  f - ev χ 1 f • H.iwasawa.sphericalVector χ

theorem ev_remainder (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (x : B.level.subgroup) : ev χ x (H.remainder χ f) = ev χ x f - ev χ 1 f := by
  have he := (CompactSections.standard_iff H.fac).mp
    (H.iwasawa.isStandardSphericalVector_sphericalVector χ) x
  rw [remainder, map_sub, map_smul, smul_eq_mul, show ev χ x (H.iwasawa.sphericalVector χ) = 1 from he, mul_one]

theorem locallyConstant (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) :
    IsLocallyConstant fun x : B.level.subgroup => ev χ x f := by
  obtain ⟨J, hJ⟩ := B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
    χ.smoothCharacter.toSmoothRep f
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨{y : B.level.subgroup | (x : G)⁻¹ * y ∈ J},
    J.isOpen.preimage (continuous_const.mul continuous_subtype_val), by simp, ?_⟩
  intro y hy
  have he := hJ ⟨(x : G)⁻¹ * y, hy⟩ x
  change B.eval χ f ((x : G) * ((x : G)⁻¹ * y)) = _ at he
  rwa [mul_inv_cancel_left] at he

theorem integrable_remainder (χ : B.UnramifiedCharacter) (f : B.principalSeries χ) :
    Integrable (raw s χ (H.remainder χ f)) (radicalHaar s) := by
  obtain ⟨_, _, _, h⟩ := H.cell i H.simple s H.rep _ (locallyConstant χ (H.remainder χ f))
    (by rw [ev_remainder, sub_self])
  exact (h χ (H.remainder χ f) (fun _ => rfl)).1

/-- The absolutely convergent remainder, available at every character. -/
def tailForm : Forms B := fun χ =>
  { toFun := fun f => ∫ x, raw s χ (H.remainder χ f) x ∂(radicalHaar s)
    map_add' := by
      intro f g
      have he : H.remainder χ (f + g) = H.remainder χ f + H.remainder χ g := by
        rw [remainder, remainder, remainder, map_add, add_smul]; abel
      rw [he, ← integral_add (H.integrable_remainder χ f) (H.integrable_remainder χ g)]
      rfl
    map_smul' := by
      intro c f
      have he : H.remainder χ (c • f) = c • H.remainder χ f := by
        rw [remainder, remainder, map_smul, smul_sub, smul_smul, smul_eq_mul]
      rw [he, RingHom.id_apply, smul_eq_mul, ← integral_const_mul]; rfl }

theorem flat_tail : FlatLaurent H.tailForm := by
  intro F f hf
  let ψ : B.UnramifiedCharacter := ⟨1, fun _ _ => rfl⟩
  obtain ⟨m, a, t, h⟩ := H.cell i H.simple s H.rep _ (locallyConstant ψ (H.remainder ψ (f ψ)))
    (by rw [ev_remainder, sub_self])
  refine ⟨m, a, t, fun χ => (h χ (H.remainder χ (f χ)) ?_).2⟩
  intro x
  change ev χ x (H.remainder χ (f χ)) = ev ψ x (H.remainder ψ (f ψ))
  rw [ev_remainder, ev_remainder, hf, hf, hf, hf]

/-- Simple regularization evaluated at the identity. -/
def regular : Forms B := fun χ => R.factorNum i (R.z χ i) • ev χ 1 +
  R.factorDen i (R.z χ i) • H.tailForm χ

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem factor_laurent (i : Fin R.count) :
    (Laurent fun χ => R.factorNum i (R.z χ i)) ∧ (Laurent fun χ => R.factorDen i (R.z χ i)) := by
  have hz : Laurent fun χ => R.z χ i := Laurent.character _
  unfold RootData.factorNum RootData.factorDen
  dsimp only
  cases R.kind i with
  | reduced f => exact ⟨(Laurent.const _).sub ((Laurent.const _).mul hz), (Laurent.const _).sub hz⟩
  | multipliable f =>
    simp only [pow_two]
    exact ⟨((Laurent.const _).sub ((Laurent.const _).mul hz)).mul
      ((Laurent.const _).add ((Laurent.const _).mul hz)), (Laurent.const _).sub (hz.mul hz)⟩

theorem flat : FlatLaurent H.regular := by
  intro F f hf
  simp only [regular, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, hf]
  exact ((factor_laurent i).1.mul (Laurent.const _)).add
    ((factor_laurent i).2.mul (H.flat_tail F f hf))

omit [NonarchimedeanGroup G] [LocallyCompactSpace G] in
theorem den_ne {χ : B.UnramifiedCharacter} (hz : ‖R.z χ i‖ < 1) :
    R.factorDen i (R.z χ i) ≠ 0 := by
  have h {z : ℂ} (h : ‖z‖ < 1) : 1 - z ≠ 0 := by
    intro he; rw [← sub_eq_zero.mp he, norm_one] at h; exact lt_irrefl _ h
  unfold RootData.factorDen
  cases R.kind i with
  | reduced _ => exact h hz
  | multipliable _ => apply h; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hz (by decide)

/-- The regularized form agrees with the cleared integral in the convergence region. -/
theorem integral (χ : B.UnramifiedCharacter) (hz : ‖R.z χ i‖ < 1) (f : B.principalSeries χ) :
    Integrable (raw s χ f) (radicalHaar s) ∧ H.regular χ f =
      R.factorDen i (R.z χ i) * ∫ x, raw s χ f x ∂(radicalHaar s) := by
  obtain ⟨hint, hval⟩ := BallSummation.at_one H.iwasawa H.balls H.moduli H.simple s H.rep χ hz
  have he : raw s χ f = fun x => raw s χ (H.remainder χ f) x +
      ev χ 1 f * H.iwasawa.sphericalIntegrand s χ 1 x := by
    funext x
    rw [IsIwasawa.sphericalIntegrand, mul_one, ← IsIwasawa.eval_sphericalVector]
    exact (sub_add_cancel (raw s χ f x)
      (ev χ 1 f * raw s χ (H.iwasawa.sphericalVector χ) x)).symm
  rw [he]
  have h₁ := H.integrable_remainder χ f
  have h₂ := hint.const_mul (ev χ 1 f)
  refine ⟨h₁.add h₂, ?_⟩
  rw [integral_add h₁ h₂, integral_const_mul, hval]
  change R.factorNum i (R.z χ i) * ev χ 1 f + R.factorDen i (R.z χ i) * H.tailForm χ f =
    R.factorDen i (R.z χ i) * (H.tailForm χ f + ev χ 1 f *
      (R.factorNum i (R.z χ i) / R.factorDen i (R.z χ i)))
  have hd := den_ne hz
  field_simp; ring

/-- The normalized spherical input has regularized value equal to the numerator. -/
theorem standard (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (hf : B.IsStandardSphericalVector χ f) : H.regular χ f = R.factorNum i (R.z χ i) := by
  have h : H.remainder χ f = 0 := by
    apply principalSeries_eq_of_eval_level H.fac
    intro x
    have he (y) : ev χ y f = 1 := (CompactSections.standard_iff H.fac).mp hf y
    change ev χ x (H.remainder χ f) = 0
    rw [ev_remainder, he, he, sub_self]
  have ht : H.tailForm χ f = 0 := by
    change ∫ x, raw s χ (H.remainder χ f) x ∂(radicalHaar s) = 0
    rw [h]; exact integral_zero _ _
  simp only [regular, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, ht,
    show ev χ 1 f = 1 from hf.2, mul_one, mul_zero, add_zero]

open Langlands.ClosedSemidirect

include H in
private theorem raw_unipotent (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (u : B.borel.U) :
    ∫ x, raw s χ ((B.principalSeries χ).representation u f) x ∂(radicalHaar s) =
      ∫ x, raw s χ f x ∂(radicalHaar s) := by
  obtain ⟨hdec, hconj⟩ := BallSummation.complement H.decomp H.simple s H.rep
  obtain ⟨v, hv, c, hc, he⟩ := hdec u u.property
  have hw : raw s χ ((B.principalSeries χ).representation u f) =
      fun x => raw s χ f (x * ⟨c, hc⟩) := by
    funext x
    have hx := hconj x x.property v hv
    have hmul : (s.element : G)⁻¹ * x * u = (B.borel.sectionU ⟨_, hx⟩ : G) *
        ((s.element : G)⁻¹ * ((x * ⟨c, hc⟩ : B.intertwiningRadical s) : G)) := by
      rw [he, Triple.sectionU_val, Subgroup.coe_mul]; group
    change B.eval χ f ((s.element : G)⁻¹ * x * u) = _
    rw [hmul, eval_left, Triple.projection_sectionU, map_one, map_one, Units.val_one,
      one_mul, one_mul]
    rfl
  have := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical s)
  have : Fact (Aubert.General.IsUnimodularModulus _ (B.isClosed_intertwiningRadical s)) :=
    ⟨H.moduli.1 s⟩
  rw [hw, integral_mul_right_eq_self]

include H in
private theorem raw_torus (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (m : B.borel.M) :
    ∫ x, raw s χ ((B.principalSeries χ).representation m f) x ∂(radicalHaar s) =
      (B.borel.halfModulus m : ℂ) * (χ.toMonoidHom (B.leviConj s.element m) : ℂ) *
        ∫ x, raw s χ f x ∂(radicalHaar s) := by
  obtain ⟨hop, hd⟩ := H.moduli.2
  have hδ := (hd i H.simple s H.rep).2 m
  have hmn := le_normalizer_intertwiningRadical hop s m.property
  have := locallyCompactSpace_of_isClosed (B.isClosed_intertwiningRadical s)
  let C := HaarModulus.normalizerConj (B.intertwiningRadical s) ⟨m, hmn⟩
  have hw : raw s χ ((B.principalSeries χ).representation m f) = fun x =>
      (B.borel.halfModulus (B.leviConj s.element m) : ℂ) *
      (χ.toMonoidHom (B.leviConj s.element m) : ℂ) * raw s χ f (C.symm x) := by
    funext x
    have hmul : (s.element : G)⁻¹ * x * m = (B.borel.sectionM (B.leviConj s.element m) : G) *
        ((s.element : G)⁻¹ * (C.symm x : G)) := by
      simp only [C, Triple.sectionM_val, leviConj_apply, HaarModulus.normalizerConj_symm_apply]
      group
    change B.eval χ f ((s.element : G)⁻¹ * x * m) = _
    rw [hmul, eval_left, Triple.projection_sectionM]
    rfl
  have hint := HaarModulus.integral_normalizerConj_symm (B.intertwiningRadical s) ⟨m, hmn⟩
    (radicalHaar s) (raw s χ f)
  rw [hw, integral_const_mul]
  unfold C
  rw [hint, NNReal.smul_def, Complex.real_smul]
  have hmod : ((HaarModulus.normalizerCharacter (B.intertwiningRadical s) ⟨m, hmn⟩ : ℝ≥0) :
      ℝ) = ((B.radicalModulus hop s m : ℝ≥0) : ℝ) := rfl
  rw [hmod, ← hδ]; ring

/-- Covariance extends to the singular parameters by the Laurent identity principle. -/
theorem covariance (χ : B.UnramifiedCharacter) (f : B.principalSeries χ)
    (u : B.borel.U) (m : B.borel.M) :
    H.regular χ ((B.principalSeries χ).representation ((u : G) * m) f) =
      (B.borel.halfModulus m : ℂ) * (χ.toMonoidHom (B.leviConj s.element m) : ℂ) *
        H.regular χ f := by
  choose a ha using CompactSections.extend M H.iwasawa f
  let F (x : B.level.subgroup) := B.eval χ f x
  have hl := H.flat.translate H.fac H.iwasawa ((u : G) * m) F a ha
  have hr := (Laurent.mono (B := B) (B.borel.halfModulus m : ℂ) (B.leviConj s.element m)).mul
    (H.flat F a ha)
  have he : a χ = f := principalSeries_eq_of_eval_level H.fac (ha χ)
  rw [← he]
  refine Laurent.extend i hl hr ?_ χ
  intro ψ hz
  simp only [LinearMap.comp_apply]
  rw [(H.integral ψ hz _).2, (H.integral ψ hz (a ψ)).2, map_mul, Module.End.mul_apply,
    H.raw_unipotent, H.raw_torus]
  ring

/-- Realize the translated functional as a vector in the target representation. -/
theorem exists_vector (χ ψ : B.UnramifiedCharacter)
    (h : ψ.toMonoidHom = χ.weylCharacter (R.reflection i)) (f : B.principalSeries χ) :
    ∃ v : B.principalSeries ψ, ∀ g, B.eval ψ v g =
      H.regular χ ((B.principalSeries χ).representation g f) := by
  obtain ⟨J, hJ⟩ := B.trivialRadical.normalizedInductionFunctor_exists_openSubgroup
    χ.smoothCharacter.toSmoothRep f
  refine ⟨B.trivialRadical.smoothFunctionOf B.borel.halfModulus
    ψ.smoothCharacter.toSmoothRep.representation
    (fun g => H.regular χ ((B.principalSeries χ).representation g f)) ?_ J ?_, fun _ => rfl⟩
  · intro u m g
    rw [map_mul, Module.End.mul_apply, H.covariance]
    have he : ψ.toMonoidHom m = χ.toMonoidHom (B.leviConj s.element m) := by
      rw [h, ← H.rep, WeylRepresentative.classOf, B.weylCharacter_mk]; rfl
    change _ = (1 * (B.borel.halfModulus m : ℂ)) * ((ψ.toMonoidHom m : ℂ) * _)
    rw [one_mul, he, mul_assoc]
    rfl
  · intro x g
    have hx : (B.principalSeries χ).representation x f = f :=
      principalSeries_eq_of_eval_level H.fac fun y => hJ x y
    rw [map_mul, Module.End.mul_apply, hx]

/-- The simple operator, including at the roots of the denominator. -/
def operator (χ ψ : B.UnramifiedCharacter)
    (h : ψ.toMonoidHom = χ.weylCharacter (R.reflection i)) : WeylIntertwiner χ ψ where
  toFun f := (H.exists_vector χ ψ h f).choose
  map_add' f g := by
    apply principalSeries_eq_of_eval_level H.fac
    intro x
    change _ = B.eval ψ (H.exists_vector χ ψ h f).choose x +
      B.eval ψ (H.exists_vector χ ψ h g).choose x
    rw [(H.exists_vector χ ψ h _).choose_spec, (H.exists_vector χ ψ h f).choose_spec,
      (H.exists_vector χ ψ h g).choose_spec, map_add, map_add]
  map_smul' c f := by
    apply principalSeries_eq_of_eval_level H.fac
    intro x
    change _ = c • B.eval ψ (H.exists_vector χ ψ h f).choose x
    rw [(H.exists_vector χ ψ h _).choose_spec, (H.exists_vector χ ψ h f).choose_spec,
      map_smul, map_smul]
  isIntertwining' g := by
    apply LinearMap.ext
    intro f
    apply principalSeries_eq_of_eval_level H.fac
    intro x
    change B.eval ψ (H.exists_vector χ ψ h ((B.principalSeries χ).representation g f)).choose x =
      B.eval ψ (H.exists_vector χ ψ h f).choose ((x : G) * g)
    rw [(H.exists_vector χ ψ h _).choose_spec, (H.exists_vector χ ψ h f).choose_spec,
      map_mul, Module.End.mul_apply]

theorem eval_operator (χ ψ : B.UnramifiedCharacter)
    (h : ψ.toMonoidHom = χ.weylCharacter (R.reflection i)) (f : B.principalSeries χ) (g : G) :
    B.eval ψ (H.operator χ ψ h f) g = H.regular χ ((B.principalSeries χ).representation g f) :=
  (H.exists_vector χ ψ h f).choose_spec g

end SimpleStep

end Langlands.BaseChange.Unitary.PrincipalSeries
