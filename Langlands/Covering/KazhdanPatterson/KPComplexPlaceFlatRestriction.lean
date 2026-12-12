import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceUpperLift
import Langlands.Covering.KazhdanPatterson.KPComplexSimpleFiber
import Langlands.Covering.KazhdanPatterson.KPEisensteinFlatCenterCharacter
import Langlands.Covering.KazhdanPatterson.KPExceptionalRootCharacters
import Langlands.Covering.KazhdanPatterson.SplittingGerms
import Langlands.Covering.GenuineBorelIntertwiningTorusLaw
import Langlands.Global.ArchimedeanPlaceRootFactors
import Langlands.LocalFactor.ComplexCharacterExistence

/-! # Restriction of an adelic flat family to a split complex place -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Langlands.Archimedean Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear Langlands.Global Langlands.Global.PrimitiveAdelicHeight
open Langlands.LocalFactor.Archimedean Langlands.KazhdanPatterson.SimpleFiber
open scoped Classical ContDiff Manifold Matrix.Norms.Operator NNReal

namespace Langlands.KazhdanPatterson

universe u w

attribute [local instance] trivialCoefficientAction

private theorem complexUnit_exists_pow_eq {n : ℕ} [NeZero n] (a : ℂˣ) :
    ∃ b : ℂˣ, b ^ n = a := by
  let z := Complex.log (a : ℂ) / n
  refine ⟨Units.mk0 (Complex.exp z) (Complex.exp_ne_zero z), Units.ext ?_⟩
  change (Complex.exp z) ^ n = (a : ℂ)
  rw [← Complex.exp_nat_mul, show (n : ℂ) * z = Complex.log (a : ℂ) from
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)), Complex.exp_log a.ne_zero]

/-- Restriction to a continuous complex place splitting is smooth at any right multiplier
with trivial projection at that place. -/
theorem contMDiff_comp_complexPlaceLift {K : Type u} [Field K] [NumberField K]
    {n r : ℕ} [NeZero n] (P : ArchimedeanPlaceModel K ℂ)
    {E : Type w} [Group E] [TopologicalSpace E] {p : E →* AdelicGL K r}
    (hc : p.ker ≤ Subgroup.center E) (hk : ∀ z ∈ p.ker, z ^ n = 1)
    (s : GeneralLinear r ℂ →* E) (hs : ∀ x, p (s x) = P.inclusion r x)
    (hsc : Continuous s) {f : E → ℂ} (hf : IsArchimedeanSmooth p f)
    (g : E) (hg : P.component (p g) = 1) :
    ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞ (fun x => f (s x * g)) := by
  let t := (MulAut.conj g).toMonoidHom.comp s
  have hp : p.comp t = p.comp s := MonoidHom.ext fun y => by
    change p (g * s y * g⁻¹) = p (s y)
    rw [map_mul, map_mul, map_inv, hs, ← (P.commute_inclusion hg y).eq, mul_inv_cancel_right]
  have heq := eventually_eq_lifts_of_powerMapOpenAtOne
    (powerMapOpenAtOne_generalLinear r n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    hc hk t s hp
  intro x
  obtain ⟨H, hH⟩ := hf (s x * g)
  let R (y : GeneralLinear r ℂ) := P.mixedInclusion r (x⁻¹ * y)
  have hR : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ArchimedeanMatrix K r) ∞ R :=
    P.contMDiff_mixedInclusion.comp (contMDiff_const.mul contMDiff_id)
  have hmodel : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞
      (fun y => H.val ((archimedeanGLCoordinates K r).symm (R y))) :=
    H.property.comp hR
  have hlim : Filter.Tendsto (fun y : GeneralLinear r ℂ => x⁻¹ * y) (nhds x) (nhds 1) := by
    have hcont : Continuous (fun y : GeneralLinear r ℂ => x⁻¹ * y) :=
      continuous_const.mul continuous_id
    simpa only [inv_mul_cancel] using hcont.tendsto x
  have htend : Filter.Tendsto (fun y => s (x⁻¹ * y)) (nhds x) (nhds (1 : E)) := by
    simpa only [Function.comp_def, map_one] using (hsc.tendsto 1).comp hlim
  apply hmodel.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [htend.eventually hH, hlim.eventually heq] with y hy hy'
  have hcomm : g * s (x⁻¹ * y) = s (x⁻¹ * y) * g := mul_inv_eq_iff_eq_mul.mp hy'
  have hmul : (s x * g) * s (x⁻¹ * y) = s y * g := by
    rw [mul_assoc, hcomm, ← mul_assoc, ← map_mul, mul_inv_cancel_left]
  simpa only [hmul] using hy ((archimedeanGLCoordinates K r).symm (R y))
    (hs (x⁻¹ * y))

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  {v : NumberField.InfinitePlace K} (hv : v.IsComplex)
  [TopologicalSpace D.cocycle.Extension]
  {σ : RationalGL K r →* D.cocycle.Extension}
  (U : UnipotentLiftFamily (kpNumberFieldAdelicProjection D) σ)
  (η : kpPowerCenterPreimage D c →* ℂˣ)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => kpPowerCenterPreimage D c
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsComplex hv
local notation "V" => (Fin r → ℂ)

private theorem inclusion_diagonal (a : Fin r → ℂˣ) :
    (Pᵥ).inclusion r (Iwasawa.diagonalUnits a) =
      GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
        (fun i => (Pᵥ).unitIdele.toMonoidHom (a i)) :=
  (congrArg ((Pᵥ).inclusion r) (show Iwasawa.diagonalUnits a =
    GroupScheme.GeneralLinear.diagonalMatrixUnits ℂ a from Units.ext rfl)).trans
    ((Pᵥ).inclusion_diagonalMatrixUnits a)

/-- In a split complex factor every lifted diagonal belongs to the power center. -/
def kpComplexPlaceDiagonalLift (s : GeneralLinear r ℂ →* E)
    (hs : ∀ x, p (s x) = (Pᵥ).inclusion r x) : (Fin r → ℂˣ) →* M :=
  (s.comp Iwasawa.diagonalUnits).codRestrict M fun a => by
    have h (i : Fin r) : ∃ b : ℂˣ, b ^ n = a i := complexUnit_exists_pow_eq (a i)
    choose b hb using h
    let unitIdele := (Pᵥ).unitIdele.toMonoidHom
    have ha : (fun i => unitIdele (a i)) = (fun i => unitIdele (b i)) ^ n := by
      funext i
      change _ = (unitIdele (b i)) ^ n
      rw [← map_pow, hb]
    change p (s (Iwasawa.diagonalUnits a)) ∈ kpPowerCenterImage K r n c
    rw [hs, inclusion_diagonal hv, ha]
    exact diagonalMatrixUnits_pow_mem_kpPowerCenterImage c _

private theorem full_complexPlaceIdele (a : ℂˣ) :
    ((IdeleAbsoluteValue.full K ((Pᵥ).unitIdele a) : ℝ≥0) : ℝ) = ‖(a : ℂ)‖ ^ 2 := by
  change ((IdeleAbsoluteValue.full K
    (infiniteIdeleInclusion K v (Units.map (Pᵥ).ringEquiv.symm.toMonoidHom a)) : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.coe_full_infiniteIdeleInclusion, hv.mult_eq_two]
  change ‖(Pᵥ).ringEquiv.symm (a : ℂ)‖ ^ 2 = _
  rw [(Pᵥ).isometry_ringEquiv_symm.norm_map_of_map_zero (map_zero _) a.val]

omit [TopologicalSpace D.cocycle.Extension] in
/-- On the split complex diagonal, the normalized adelic weight of the twisted
character is the complex principal-series character at the shifted exponents. -/
theorem kpComplexPlaceDiagonalTwistedWeight
    (s : GeneralLinear r ℂ →* E) (hs : ∀ x, p (s x) = (Pᵥ).inclusion r x)
    (k : Fin r → ℤ) (e ν : V)
    (hdiag : ∀ a : Fin r → ℂˣ, (η (kpComplexPlaceDiagonalLift D c hv s hs a) : ℂ) =
      ∏ i, kpComplexCharacter (k i) (e i) (a i))
    (a : Fin r → ℂˣ) :
    (kpEisensteinTwist D c ν η (kpComplexPlaceDiagonalLift D c hv s hs a) : ℂ) *
      (borelHalfModulus p ⟨kpComplexPlaceDiagonalLift D c hv s hs a,
        kpPowerCenterPreimage_le_borelPreimage D c
          (kpComplexPlaceDiagonalLift D c hv s hs a).property⟩ : ℂ) =
    principalSeriesCharacter ℂ r (kpComplexCharacterFamily k (e + ν)) a := by
  let P := (Pᵥ)
  let δ := kpComplexPlaceDiagonalLift D c hv s hs
  have hproj : p (δ a) = GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
      (fun i => P.unitIdele.toMonoidHom (a i)) := by
    change p (s (Iwasawa.diagonalUnits a)) = _
    rw [hs, inclusion_diagonal hv]
  have hcoords : kpPowerCenterCoordinates D c (δ a) = fun i => P.unitIdele.toMonoidHom (a i) := by
    have hp' := (kpPowerCenterCoordinates_spec D c (δ a)).trans hproj
    funext i
    apply Units.ext
    simpa only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq]
      using congrArg (fun g : AdelicGL K r => g.val i i) hp'
  change (kpEisensteinTwist D c ν η (δ a) : ℂ) * _ = _
  rw [kpEisensteinTwist_apply, hdiag, hcoords,
    borelHalfModulus_of_map_eq_diagonal _ hproj, borelHeightCharacter]
  have hFull (i : Fin r) :
      ((IdeleAbsoluteValue.full K (P.unitIdele.toMonoidHom (a i)) : ℝ≥0) : ℝ) =
        ‖(a i : ℂ)‖ ^ 2 := full_complexPlaceIdele hv (a i)
  simp only [hFull, Complex.ofReal_prod, principalSeriesCharacter,
    Complex.finrank_real_complex, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [kpComplexCharacterFamily_apply]
  simp only [Complex.ofReal_cpow (by positivity : 0 ≤ ‖(a i : ℂ)‖ ^ 2), borelRho]
  have hRho : (((r : ℝ) - 1 - 2 * (i.val : ℝ)) / 2 : ℝ) =
      ((r : ℝ) - 1) / 2 - i.val := by ring
  rw [hRho]
  simp only [kpComplexCharacter, mul_assoc]
  have hne : ((‖(a i : ℂ)‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (norm_ne_zero_iff.mpr (a i).ne_zero))
  rw [← mul_assoc (((‖(a i : ℂ)‖ ^ 2 : ℝ) : ℂ) ^ e i), ← Complex.cpow_add _ _ hne]
  push_cast
  rfl

/-- Removing the common height at the argument away from the complex place gives the
local flat family with its starting diagonal exponents. -/
def kpComplexPlaceFlatFamily (s : GeneralLinear r ℂ →* E) (g : E)
    (e : V) (f : E → ℂ) (z : V) (x : GeneralLinear r ℂ) : ℂ :=
  (borelIwasawaHeightCharacter (z - e) (p g))⁻¹ * flatBorelFamily p f (z - e) (s x * g)

/-- The inducing character on the complex split diagonal has polar parameters. With
these parameters, the normalized restriction of each smooth adelic flat family is a
flat family in the complex principal series. -/
def KPComplexPlaceFlatRestrictionStatement : Prop :=
  (∀ a : A, a ^ n = 1) → Continuous η →
  ∀ (s : GeneralLinear r ℂ →* E) (hs : ∀ x, p (s x) = (Pᵥ).inclusion r x),
    Continuous s →
    ∃ (k : Fin r → ℤ) (e : V),
      (∀ a : Fin r → ℂˣ, (η (kpComplexPlaceDiagonalLift D c hv s hs a) : ℂ) =
        ∏ i, kpComplexCharacter (k i) (e i) (a i)) ∧
      ∀ (f : E → ℂ), IsArchimedeanSmooth p f →
        (∀ ν : V, IsBorelInducedLaw p U M (kpPowerCenterPreimage_le_borelPreimage D c)
          (kpEisensteinTwist D c ν η) (flatBorelFamily p f ν)) →
        ∀ g : E, (Pᵥ).component (p g) = 1 →
          IsKPComplexFlatFamily k (kpComplexPlaceFlatFamily D s g e f)

set_option maxHeartbeats 1300000 in
theorem kpComplexPlaceFlatRestriction : KPComplexPlaceFlatRestrictionStatement D c hv U η := by
  intro hA hη s hs hsc
  let P := (Pᵥ)
  let δ := kpComplexPlaceDiagonalLift D c hv s hs
  have hδ : Continuous δ :=
    (hsc.comp (continuous_diagonalUnits (n := r) (K := ℂ))).subtype_mk _
  let φ (i : Fin r) : ℂˣ →ₜ* ℂˣ :=
    { toMonoidHom := η.comp (δ.comp (MonoidHom.mulSingle (fun _ : Fin r => ℂˣ) i))
      continuous_toFun := hη.comp (hδ.comp (continuous_pi fun j => by
        by_cases h : j = i
        · subst j
          simpa only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same] using
            (continuous_id' : Continuous (fun z : ℂˣ => z))
        · simpa only [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne h] using
            (continuous_const : Continuous (fun _ : ℂˣ => (1 : ℂˣ))))) }
  let d (i : Fin r) := complexCharacterData (φ i)
  let k (i : Fin r) := (d i).weight
  let e (i : Fin r) := (d i).exponent
  have hφ (i : Fin r) (z : ℂˣ) :
      (φ i z : ℂ) = kpComplexCharacter (k i) (e i) z := by
    have he := (d i).character_eq z
    change (φ i z : ℂ) = _ at he
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      Complex.cpow_mul_ofReal_nonneg (norm_nonneg (z : ℂ)), Real.rpow_two] at he
    exact he
  have hdiag (a : Fin r → ℂˣ) :
      (η (δ a) : ℂ) = ∏ i, kpComplexCharacter (k i) (e i) (a i) := by
    calc
      _ = (η (δ (∏ i, Pi.mulSingle i (a i))) : ℂ) := by rw [Finset.univ_prod_mulSingle]
      _ = ∏ i, (φ i (a i) : ℂ) := by
        change ((Units.coeHom ℂ).comp (η.comp δ)) (∏ i, Pi.mulSingle i (a i)) = _
        rw [map_prod]
        rfl
      _ = _ := Finset.prod_congr rfl fun i _ => hφ i (a i)
  refine ⟨k, e, hdiag, ?_⟩
  intro f hf hind g hg
  let L := borelUnipotentSplitting (kpNumberFieldAdelicProjection_ker_le_center D)
    (kpNumberFieldAdelicProjection_ker_pow D hA) (Nat.pos_of_neZero n)
    (kpNumberFieldAdelicProjection_surjective D)
  have hL : IsCompatibleBorelLift U L.val := isCompatibleBorelLift_splitting U
    (Nat.pos_of_neZero n) (kpNumberFieldAdelicProjection_ker_le_center D)
    (kpNumberFieldAdelicProjection_ker_pow D hA) (kpNumberFieldAdelicProjection_surjective D)
  have hU : s.comp (upperUnipotent r ℂ).subtype = L.val.comp P.upperUnipotentInclusion := by
    apply hom_eq_of_pow_surjective (kpNumberFieldAdelicProjection_ker_le_center D)
      (kpNumberFieldAdelicProjection_ker_pow D hA)
      (upperUnipotentPowerEquiv n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0)).surjective
    intro u
    change p (s u.val) = p (L.val (P.upperUnipotentInclusion u))
    rw [hs, L.property]
    rfl
  refine ⟨?_, ?_⟩
  · intro z
    let ν := z - e
    let B := borelIwasawaHeightCharacter ν (p g)
    let F := flatBorelFamily p f ν
    have hSmooth : ContMDiff (matrixModel ℂ r) 𝓘(ℝ, ℂ) ∞
        (fun x => B⁻¹ * F (s x * g)) :=
      ((B⁻¹ • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ).contDiff.contMDiff.comp
        (contMDiff_comp_complexPlaceLift P (kpNumberFieldAdelicProjection_ker_le_center D)
          (fun a ha => kpNumberFieldAdelicProjection_ker_pow D hA a ha) s hs hsc
          (hf.flatBorelFamily ν) g hg)
    refine ⟨hSmooth, fun a u x => ?_⟩
    have htorus :
        (kpEisensteinTwist D c ν η (δ a) : ℂ) *
          (borelHalfModulus p ⟨δ a, kpPowerCenterPreimage_le_borelPreimage D c (δ a).property⟩ : ℂ) =
        principalSeriesCharacter ℂ r (kpComplexCharacterFamily k z) a := by
      rw [← show e + ν = z by simp [ν]]
      exact kpComplexPlaceDiagonalTwistedWeight D c hv η s hs k e ν hdiag a
    have hleft (y : E) : F (s (Iwasawa.diagonalUnits a) * y) =
        principalSeriesCharacter ℂ r (kpComplexCharacterFamily k z) a * F y := by
      change flatBorelFamily p f ν ((δ a : E) * y) = _
      rw [(hind ν).1 (δ a) y, htorus]
    have hunip (y : E) : F (s u.val * y) = F y := by
      rw [show s u.val = L.val (P.upperUnipotentInclusion u) from DFunLike.congr_fun hU u]
      exact invariant_borelLift_of_block U L.val hL F (hind ν).2 _ _
    change B⁻¹ * F (s (Iwasawa.diagonalUnits a * u.val * x) * g) =
      principalSeriesCharacter ℂ r (kpComplexCharacterFamily k z) a * (B⁻¹ * F (s x * g))
    simp only [map_mul, mul_assoc, hleft, hunip]
    ring
  · intro z z' κ hκ
    have hcompact (ν : V) : flatBorelFamily p f ν (s κ * g) =
        borelIwasawaHeightCharacter ν (p g) * f (s κ * g) := by
      rw [flatBorelFamily_eq_borelIwasawaHeightCharacter, map_mul, hs,
        (P.commute_inclusion hg κ).eq]
      simp only [borelIwasawaHeightCharacter,
        iwasawaNorm_mul_right K r _ _ ⟨_, P.inclusion_mem_standardCompact hκ⟩]
    have hB (ν : V) : borelIwasawaHeightCharacter ν (p g) ≠ 0 := Complex.exp_ne_zero _
    simp only [kpComplexPlaceFlatFamily, hcompact, ← mul_assoc, inv_mul_cancel₀ (hB _), one_mul]

end Langlands.KazhdanPatterson
