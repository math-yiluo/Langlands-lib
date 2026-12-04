import Langlands.Automorphic.DivisionZeta.Theta
import Langlands.Global.AdelicPrincipalQuotientProduct
import Langlands.Global.RankinSelberg.CuspCentralBound
import Langlands.GroupScheme.FiniteAlgebraUnitPointTopology

/-! # The real scalar parameter and the norm-one group -/

noncomputable section

set_option autoImplicit false

open CategoryTheory MeasureTheory MeasureTheory.Measure
open scoped CategoryTheory.MonObj Classical ENNReal NNReal Matrix TensorProduct

namespace Langlands.Automorphic.DivisionZeta

/- Under `Nontrivial A` the instance `Module.FaithfullyFlat.instOfNontrivialOfFree` would give a
second proof of `Module.Free F A`, and hence a second elaboration of the group scheme
`FiniteAlgebraUnits.groupScheme (Module.finBasis F A)`.  The two are definitionally equal, but the
group scheme is reducible and unifying them unfolds its construction; keep the instance path used
by the definitions of the statement module. -/
attribute [-instance] Module.FaithfullyFlat.instOfNontrivialOfFree

open Global GroupScheme CentralSimple AdelicGroupPoints RestrictionSplitCentre
open Langlands.Automorphic.CuspidalL2
open Global.RankinSelbergGlobal Global.RankinSelbergGlobal.EqualAnalytic

variable (F A : Type) [Field F] [NumberField F] [Ring A] [Algebra F A]
  [FiniteDimensional F A]

local notation "R" => Adeles F
local notation "B" => AdelicAlgebra F A
local notation "d" => Module.finrank F A
local notation "b" => Module.finBasis F A
local notation "G" => FiniteAlgebraUnits.groupScheme (Module.finBasis F A)
local notation "P" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "GL" => GroupScheme.GeneralLinear.groupScheme (Fin d) (CommRingCat.of F)
local notation "ρ" => FiniteAlgebraUnits.rightRegularRepresentation (Module.finBasis F A)
local notation "ι" => Langlands.GeneralLinear.inverseTranspose d R

/-- The scalar ray with archimedean value `exp t` and finite value one. -/
def divisionRay (t : ℝ) : P := divisionPositiveScalar F A (expUnit t)

@[simp] theorem divisionRay_zero : divisionRay F A 0 = 1 := by
  rw [divisionRay, CuspCentralBound.expUnit_zero, map_one]

theorem divisionRay_add (s t : ℝ) : divisionRay F A (s + t) = divisionRay F A s * divisionRay F A t := by
  rw [divisionRay, expUnit_add, map_mul]
  rfl

@[simp] theorem divisionRay_neg (t : ℝ) : divisionRay F A (-t) = (divisionRay F A t)⁻¹ := by
  rw [divisionRay, CuspCentralBound.expUnit_neg, map_inv]
  rfl

private theorem adelicUnitEquiv_divisionAdelicScalar (a : Ideles F) :
    adelicUnitEquiv F A (divisionAdelicScalar F A a) = Units.map (algebraMap R B) a :=
  (adelicUnitEquiv F A).apply_symm_apply _

theorem divisionRay_eq (t : ℝ) :
    divisionRay F A t = divisionAdelicScalar F A (PositiveRealIdeles.full F (expUnit t)) := rfl

theorem continuous_divisionRay : Continuous (divisionRay F A) := by
  let : TopologicalSpace B := moduleTopology R B
  have : IsModuleTopology R B := ⟨rfl⟩
  have : ContinuousAdd B := IsModuleTopology.toContinuousAdd R B
  have hm : Continuous (algebraMap R B : R →* B) :=
    IsModuleTopology.continuous_of_linearMap (Algebra.linearMap R B)
  have hu : Continuous (Units.map (algebraMap R B : R →* B)) := Continuous.units_map _ hm
  have hs : Continuous (fun u : Bˣ => (adelicUnitEquiv F A).symm u) :=
    (FiniteAlgebraUnits.affinePointsContinuousEquiv (b) : P ≃ₜ* Bˣ).symm.continuous
  exact hs.comp (hu.comp
    ((PositiveRealIdeles.full F).continuous.comp CuspCentralBound.continuous_expUnit))

theorem divisionRay_commute (t : ℝ) (g : P) : Commute (divisionRay F A t) g := by
  change divisionAdelicScalar F A (PositiveRealIdeles.full F (expUnit t)) * g =
    g * divisionAdelicScalar F A (PositiveRealIdeles.full F (expUnit t))
  apply (adelicUnitEquiv F A).injective
  simp only [map_mul, adelicUnitEquiv_divisionAdelicScalar F A]
  apply Units.ext
  exact Algebra.commutes _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1600000 in
private theorem adelicRightRegular_ray (t : ℝ) :
    adelicRightRegular F A (divisionRay F A t) =
      AdelicGL.scalar F d (PositiveRealIdeles.full F (expUnit t))⁻¹ :=
  rightRegularAdelic_divisionScalar F A (PositiveRealIdeles.full F (expUnit t))

private theorem inverseTranspose_adelicRightRegular_ray (t : ℝ) :
    ι (adelicRightRegular F A (divisionRay F A t)) =
      AdelicGL.scalar F d (PositiveRealIdeles.full F (expUnit t)) := by
  rw [adelicRightRegular_ray F A, map_inv]
  apply Units.ext
  rw [inverseTranspose_val, inv_inv]
  change (Matrix.scalar (Fin d) ((PositiveRealIdeles.full F (expUnit t) : Ideles F) : R))ᵀ =
    Matrix.scalar (Fin d) ((PositiveRealIdeles.full F (expUnit t) : Ideles F) : R)
  rw [Matrix.scalar_apply, Matrix.diagonal_transpose]

omit [FiniteDimensional F A] in
private theorem scalar_ray_eq_torInf (t : ℝ) :
    AdelicGL.scalar F d (PositiveRealIdeles.full F (expUnit t)) =
      AdelicGL.ofInfinite F d (torInf F d fun _ => t) := by
  apply Units.ext
  rw [ofInfinite_torInf_val]
  change Matrix.scalar (Fin d) ((PositiveRealIdeles.full F (expUnit t) : Ideles F) : R) = _
  rw [Matrix.scalar_apply]
  rfl

variable [Algebra.IsCentral F A] [IsSimpleRing A]

/-- The rate of growth of the log reduced norm in the scalar parameter. -/
def divisionRate : ℝ := (Module.finrank ℚ F : ℝ) * (reducedDegree F A : ℝ)

theorem divisionRate_pos : 0 < divisionRate F A :=
  mul_pos (Nat.cast_pos.mpr Module.finrank_pos) (Nat.cast_pos.mpr (reducedNorm_degree_spec F A).1)

theorem divisionRate_mul_degree :
    divisionRate F A * (reducedDegree F A : ℝ) = ((d * Module.finrank ℚ F : ℕ) : ℝ) := by
  rw [(reducedNorm_degree_spec F A).2]
  push_cast
  unfold divisionRate
  ring

private theorem reducedNormScalar (a : Ideles F) :
    reducedNormUnits F A R (adelicUnitEquiv F A (divisionAdelicScalar F A a)) =
      a ^ reducedDegree F A := by
  apply Units.ext
  rw [adelicUnitEquiv_divisionAdelicScalar F A]
  change reducedNorm F A R ((a : R) ⊗ₜ[F] (1 : A)) = _
  exact reducedNorm_scalar F A R (a : R)

theorem reducedNormAbs_ray (t : ℝ) :
    reducedNormAbs F A (divisionRay F A t) = Real.exp (divisionRate F A * t) := by
  change ((IdeleAbsoluteValue.full F
    (reducedNormUnits F A R (adelicUnitEquiv F A
      (divisionAdelicScalar F A (PositiveRealIdeles.full F (expUnit t))))) : ℝ≥0) : ℝ) = _
  rw [reducedNormScalar, map_pow, PositiveRealIdeles.absoluteValue_full, ← pow_mul,
    Units.val_pow_eq_pow_val, NNReal.coe_pow, coe_expUnit, ← Real.exp_nat_mul]
  push_cast
  rfl

variable [Nontrivial A] (hdiv : ∀ a : A, a ≠ 0 → IsUnit a)

include hdiv in
theorem continuous_reducedNormAbs : Continuous (reducedNormAbs F A) := by
  have hn : (reducedDegree F A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (reducedNorm_degree_spec F A).1.ne'
  have he (g : P) : reducedNormAbs F A g =
      Real.exp (Real.log (absDet F d (adelicRightRegular F A g⁻¹)) / reducedDegree F A) := by
    rw [absDet_adelicRightRegular F A hdiv, inv_inv, Real.log_pow, mul_comm,
      mul_div_cancel_right₀ _ hn, Real.exp_log (reducedNormAbs_pos F A g)]
  rw [show reducedNormAbs F A = fun g => Real.exp (Real.log
    (absDet F d (adelicRightRegular F A g⁻¹)) / reducedDegree F A) from funext he]
  have hc := (continuous_absDet F d).comp ((adelicRightRegular F A).continuous.comp continuous_inv)
  exact Real.continuous_exp.comp ((hc.log (fun g => (absDet_pos F d _).ne')).div_const _)

include hdiv in
set_option maxHeartbeats 1600000 in
theorem reducedNormAbs_normOne (g : H) : reducedNormAbs F A g.val = 1 := by
  have hm : AdelicGroupPoints.map F G GL ρ g.val⁻¹ ∈ normOneSubgroup F GL :=
    (mapNormOne F G GL ρ g⁻¹).property
  rw [GeneralLinearGroupPoints.mem_normOneSubgroup_iff_determinantNorm] at hm
  have h1 : IdeleAbsoluteValue.full F
      (AdelicGL.determinant F d (adelicRightRegular F A g.val⁻¹)) = 1 := hm
  have h : absDet F d (adelicRightRegular F A g.val⁻¹) = 1 := by
    simp only [absDet, h1, Units.val_one, NNReal.coe_one]
  rw [absDet_adelicRightRegular F A hdiv, inv_inv] at h
  exact (pow_eq_one_iff_of_nonneg (reducedNormAbs_pos F A g.val).le
    (reducedNorm_degree_spec F A).1.ne').mp h

theorem adelicTwist_mul_ray (x y : P) (t : ℝ) :
    adelicTwist F A hdiv x (y * divisionRay F A t) =
      AdelicGL.ofInfinite F d (torInf F d (fun _ => t)) * adelicTwist F A hdiv x y := by
  unfold adelicTwist
  rw [map_mul, map_mul, inverseTranspose_adelicRightRegular_ray F A, ← mul_assoc,
    (AdelicGL.scalar_commute F d _ _).eq.symm, scalar_ray_eq_torInf]

include hdiv in
/-- The matrix bound in the scalar parameter, uniformly on compact sets of the two arguments. -/
theorem divisionThetaNorm_ray_bound {Φ : B → ℂ}
    (hΦ : IsRowDominated F d (rowTest F A Φ)) {K L : Set P} (hK : IsCompact K) (hL : IsCompact L)
    (r : ℝ) (hr : divisionRate F A * (reducedDegree F A : ℝ) < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ K, ∀ y ∈ L, ∀ t : ℝ,
      divisionThetaNorm F A Φ x (y * divisionRay F A t) ≤ ENNReal.ofReal (C * Real.exp (-(r * t))) := by
  let Q := (fun p : P × P => adelicTwist F A hdiv p.1 p.2) '' (K ×ˢ L)
  have hQ : IsCompact Q := (hK.prod hL).image (continuous_adelicTwist F A hdiv)
  rw [divisionRate_mul_degree F A] at hr
  obtain ⟨C, hC, hbound⟩ := thetaNormRealBound F d hΦ hQ r hr
  refine ⟨C, hC, fun x hx y hy t => ?_⟩
  rw [divisionThetaNorm_eq_thetaNorm F A hdiv, adelicTwist_mul_ray F A hdiv]
  exact hbound (fun _ => t) t (fun _ => le_rfl) _ ⟨(x, y), ⟨hx, hy⟩, rfl⟩

include hdiv in
/-- Poisson reflection in the logarithmic scalar coordinate on the norm-one group. -/
theorem divisionTheta_ray_poisson {Φ : B → ℂ} (hΦ : IsSchwartzBruhat F A Φ) (x y : H) (t : ℝ) :
    divisionTheta F A Φ x.val (y.val * divisionRay F A t) + Φ 0 =
      (Real.exp (-(divisionRate F A * (reducedDegree F A : ℝ) * t)) : ℂ) *
        (divisionTheta F A (fourier F A Φ) y.val (x.val * divisionRay F A (-t)) + fourier F A Φ 0) := by
  have h := divisionTheta_poisson F A hdiv hΦ x.val (y.val * divisionRay F A t)
  rw [absDet_adelicTwist F A hdiv, reducedNormAbs_inv, reducedNormAbs_normOne F A hdiv x,
    reducedNormAbs_mul, reducedNormAbs_normOne F A hdiv y, reducedNormAbs_ray,
    inv_one, one_pow, one_mul, one_mul, ← Real.exp_nat_mul, ← Complex.ofReal_inv,
    ← Real.exp_neg] at h
  have hker : divisionTheta F A (fourier F A Φ) (y.val * divisionRay F A t) x.val =
      divisionTheta F A (fourier F A Φ) y.val (x.val * divisionRay F A (-t)) := by
    unfold divisionTheta
    refine tsum_congr fun q => ?_
    rw [divisionRay_neg, mul_inv_rev]
    apply congrArg (fun g : P => fourier F A Φ (adelicUnitEquiv F A g : B))
    calc
      _ = (divisionRay F A t)⁻¹ * (y.val⁻¹ * AdelicGroupPoints.rational F G q * x.val) := by
        simp only [mul_assoc]
      _ = (y.val⁻¹ * AdelicGroupPoints.rational F G q * x.val) * (divisionRay F A t)⁻¹ :=
        (divisionRay_commute F A t (y.val⁻¹ * AdelicGroupPoints.rational F G q * x.val)).inv_left.eq
      _ = _ := by simp only [mul_assoc]
  rw [hker] at h
  have he : -((reducedDegree F A : ℝ) * (divisionRate F A * t)) =
      -(divisionRate F A * (reducedDegree F A : ℝ) * t) := by ring
  simpa only [he] using h

variable (hG : IsConnectedReductive (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)))

omit [Algebra.IsCentral F A] [IsSimpleRing A] in
include hdiv hG in
private theorem ray_mem_canonical (t : ℝ) : divisionRay F A t ∈ canonicalSubgroup F G := by
  rw [canonicalSubgroup_division_eq_positiveScalar F A hG hdiv]
  exact ⟨expUnit t, rfl⟩

private def divisionCentreEquiv : Multiplicative ℝ ≃ₜ* canonicalSubgroup F G := by
  let f : Multiplicative ℝ → canonicalSubgroup F G := fun t =>
    ⟨divisionRay F A t.toAdd, ray_mem_canonical F A hdiv hG t.toAdd⟩
  let g : canonicalSubgroup F G → Multiplicative ℝ := fun a =>
    Multiplicative.ofAdd (Real.log (reducedNormAbs F A a.val) / divisionRate F A)
  have hleft : Function.LeftInverse g f := by
    intro t
    change Multiplicative.ofAdd (Real.log (reducedNormAbs F A (divisionRay F A t.toAdd)) /
      divisionRate F A) = t
    rw [reducedNormAbs_ray, Real.log_exp, mul_comm,
      mul_div_cancel_right₀ _ (divisionRate_pos F A).ne']
    rfl
  have hsurj : Function.Surjective f := by
    intro a
    obtain ⟨u, hu⟩ := MonoidHom.mem_range.mp
      ((canonicalSubgroup_division_eq_positiveScalar F A hG hdiv).le a.property)
    refine ⟨Multiplicative.ofAdd (Real.log ((u : ℝ≥0) : ℝ)), Subtype.ext ?_⟩
    change divisionPositiveScalar F A (expUnit (Real.log ((u : ℝ≥0) : ℝ))) = a.val
    have he : expUnit (Real.log ((u : ℝ≥0) : ℝ)) = u := by
      apply Units.ext
      apply NNReal.eq
      exact Real.exp_log (by exact_mod_cast (pos_iff_ne_zero.mpr u.ne_zero))
    rw [he, hu]
  refine
    { toFun := f
      invFun := g
      left_inv := hleft
      right_inv := hleft.rightInverse_of_surjective hsurj
      map_mul' := fun t u => Subtype.ext (divisionRay_add F A t.toAdd u.toAdd)
      continuous_toFun := (continuous_divisionRay F A).subtype_mk _
      continuous_invFun := ?_ }
  exact (((continuous_reducedNormAbs F A hdiv).comp continuous_subtype_val).log
    (fun a => (reducedNormAbs_pos F A a.val).ne')).div_const _

/-- The scalar logarithm and the canonical norm-one group multiply to the full group. -/
def divisionSplit : Multiplicative ℝ × H ≃ₜ* P := by
  let e := (divisionCentreEquiv F A hdiv hG).trans (positiveCentreEquiv F G hG).symm
  let E : Multiplicative ℝ × H ≃ₜ* _ :=
    { toMulEquiv := e.toMulEquiv.prodCongr (MulEquiv.refl H)
      continuous_toFun := (e.continuous.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := (e.symm.continuous.comp continuous_fst).prodMk continuous_snd }
  exact E.trans (intrinsicNormOneDecomposition F G hG)

@[simp] theorem divisionSplit_apply (p : Multiplicative ℝ × H) :
    divisionSplit F A hdiv hG p = divisionRay F A p.1.toAdd * p.2.val := by
  rw [divisionSplit]
  change PositiveRealTorus.positivePointMap F G _ _ ((positiveCentreEquiv F G hG).symm
    (divisionCentreEquiv F A hdiv hG p.1)) * p.2.val = _
  rw [← positiveCentreEquiv_coe F G hG, ContinuousMulEquiv.apply_symm_apply]
  rfl

scoped instance divisionLogMeasurable : MeasurableSpace (Multiplicative ℝ) :=
  inferInstanceAs (MeasurableSpace ℝ)

scoped instance divisionLogBorel : BorelSpace (Multiplicative ℝ) :=
  inferInstanceAs (BorelSpace ℝ)

scoped instance divisionLogSecondCountable : SecondCountableTopology (Multiplicative ℝ) :=
  inferInstanceAs (SecondCountableTopology ℝ)

/-- Lebesgue measure on the additive logarithmic coordinate, written multiplicatively. -/
def logVolume : Measure (Multiplicative ℝ) :=
  show Measure ℝ from volume

theorem logVolume_isHaarMeasure : logVolume.IsHaarMeasure where
  toIsFiniteMeasureOnCompacts := inferInstanceAs (IsFiniteMeasureOnCompacts (volume : Measure ℝ))
  toIsOpenPosMeasure := inferInstanceAs (IsOpenPosMeasure (volume : Measure ℝ))
  map_mul_left_eq_self t := (measurePreserving_add_left (volume : Measure ℝ) t.toAdd).map_eq

theorem logVolume_sigmaFinite : SigmaFinite logVolume :=
  inferInstanceAs (SigmaFinite (volume : Measure ℝ))

/-- Lebesgue measure on the logarithmic coordinate times Haar measure on the norm-one group. -/
def divisionProductHaar : Measure (Multiplicative ℝ × H) :=
  logVolume.prod Measure.haar

omit [Nontrivial A] [Algebra.IsCentral F A] [IsSimpleRing A] in
set_option maxHeartbeats 800000 in
theorem divisionProductHaar_isHaarMeasure : (divisionProductHaar F A).IsHaarMeasure := by
  let := logVolume_isHaarMeasure
  let := logVolume_sigmaFinite
  unfold divisionProductHaar
  infer_instance

private def pulledHaar : Measure (Multiplicative ℝ × H) :=
  Measure.map (divisionSplit F A hdiv hG).symm Measure.haar

set_option maxHeartbeats 800000 in
private theorem pulledHaar_isHaarMeasure : (pulledHaar F A hdiv hG).IsHaarMeasure :=
  (divisionSplit F A hdiv hG).symm.isHaarMeasure_map _

set_option maxHeartbeats 1600000 in
/-- The common positive scalar relating product Haar to the prescribed ambient Haar. -/
def divisionHaarScalar : ℝ≥0 := by
  let := pulledHaar_isHaarMeasure F A hdiv hG
  let := divisionProductHaar_isHaarMeasure F A
  exact Measure.haarScalarFactor (pulledHaar F A hdiv hG) (divisionProductHaar F A)

set_option maxHeartbeats 1600000 in
theorem divisionHaarScalar_pos : 0 < divisionHaarScalar F A hdiv hG := by
  let := pulledHaar_isHaarMeasure F A hdiv hG
  let := divisionProductHaar_isHaarMeasure F A
  exact Measure.haarScalarFactor_pos_of_isHaarMeasure _ _

set_option maxHeartbeats 1600000 in
theorem measurePreserving_divisionSplit :
    MeasurePreserving (divisionSplit F A hdiv hG)
      (divisionHaarScalar F A hdiv hG • divisionProductHaar F A) Measure.haar := by
  let := pulledHaar_isHaarMeasure F A hdiv hG
  let := divisionProductHaar_isHaarMeasure F A
  have h : pulledHaar F A hdiv hG = divisionHaarScalar F A hdiv hG • divisionProductHaar F A :=
    Measure.isMulLeftInvariant_eq_smul _ _
  have hm : Measurable (divisionSplit F A hdiv hG : Multiplicative ℝ × H → P) :=
    (divisionSplit F A hdiv hG).continuous.measurable
  have hm' : Measurable ((divisionSplit F A hdiv hG).symm : P → Multiplicative ℝ × H) :=
    (divisionSplit F A hdiv hG).symm.continuous.measurable
  have he : (divisionSplit F A hdiv hG : Multiplicative ℝ × H → P) ∘
      (divisionSplit F A hdiv hG).symm = id :=
    funext (divisionSplit F A hdiv hG).apply_symm_apply
  refine ⟨hm, ?_⟩
  rw [← h, pulledHaar, Measure.map_map hm hm', he, Measure.map_id]

/-- The reduced-norm power in logarithmic coordinates for the zeta weight. -/
theorem reducedNormAbs_divisionSplit_cpow (p : Multiplicative ℝ × H) (s : ℂ) :
    (reducedNormAbs F A (divisionSplit F A hdiv hG p) : ℂ) ^ s =
      Complex.exp ((divisionRate F A : ℂ) * s * (p.1.toAdd : ℂ)) := by
  rw [divisionSplit_apply, reducedNormAbs_mul, reducedNormAbs_normOne F A hdiv,
    reducedNormAbs_ray, mul_one, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'),
    ← Complex.ofReal_log (Real.exp_pos _).le, Real.log_exp, Complex.ofReal_mul]
  ring_nf

end Langlands.Automorphic.DivisionZeta
