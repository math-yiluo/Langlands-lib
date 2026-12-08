import Langlands.Shimura.PEL.HarrisKottwitzQuotientTest
import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre
import Langlands.Global.AdelicCharacterLog
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Global.AdelicPositiveImageClosed
import Langlands.TraceFormula.NormOneTwoFinitePlaceSplit

/-! # The norm-one adelic group of the Harris similitude group -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution KottwitzReal KottwitzGlobal Langlands.Global
open Langlands.GroupScheme AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.Global.PositiveRealTorus Langlands.TraceFormula

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [Algebra.IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "QBase" => CommRingCat.of ℚ
local notation "G" => D.rationalGroupScheme
local notation "σ" => D.rationalInvolution
local notation "S" => SchemeModel.scalarTorus D.rationalBasis σ

private theorem characterUnits_rationalMultiplier (B : CommAlgCat QBase) (x : (G).affinePoints B) :
    characterUnits ℚ G D.rationalMultiplier B x =
      ((σ).baseChange B).multiplier (D.rationalAffinePointsEquiv B x) := by
  let T := (algSpec QBase).obj (op B)
  let i := Corepresented.affineSectionsIso (R := QBase) B
  let m := Units.map (Scheme.ΓSpecIso (CommRingCat.of B)).commRingCatIsoToRingEquiv.toMonoidHom
  change m (Gm.pointsEquiv _ T (x ≫ D.rationalMultiplier.hom.hom)) = _
  rw [show D.rationalMultiplier = SchemeModel.multiplier D.rationalBasis σ from rfl,
    SchemeModel.multiplier_points]
  have h := @Corepresented.map_affineSectionsIso_pointsEquiv QBase (similitudeFunctor.{0, 0, 0} σ)
    ((σ).similitudeCoordinateAlgebra D.rationalBasis) ((σ).similitudeCorepresentableBy D.rationalBasis) B x
  change (σ).pointsMap i.hom.hom (SchemeModel.pointsEquiv D.rationalBasis σ T x) =
    D.rationalAffinePointsEquiv B x at h
  refine Eq.trans ?_ (congrArg (((σ).baseChange B).multiplier) h)
  change m (SchemeModel.multiplierPoints D.rationalBasis σ T x) =
    Units.map i.hom.hom.toMonoidHom (SchemeModel.multiplierPoints D.rationalBasis σ T x)
  apply Units.ext
  exact DFunLike.congr_fun (Corepresented.affineSectionsIso_hom_ringHom B).symm _

private theorem rationalMultiplier_ne_zero :
    (Additive.ofMul D.rationalMultiplier : rationalCharacters G) ≠ 0 := by
  intro h
  let r : ℝˣ := Units.mk0 2 (by norm_num)
  let B := CommAlgCat.of ℚ ℝ
  let x := (D.rationalAffinePointsEquiv B).symm (scalarPoint σ r)
  have he := D.characterUnits_rationalMultiplier B x
  change characterUnits ℚ G (Additive.ofMul D.rationalMultiplier).toMul B x = _ at he
  rw [h, characterUnits_zero] at he
  have he' : (1 : ℝˣ) = KottwitzReal.multiplier σ (scalarPoint σ r) :=
    he.trans (congrArg (KottwitzReal.multiplier σ)
      ((D.rationalAffinePointsEquiv B).apply_symm_apply _))
  rw [multiplier_scalarPoint] at he'
  have hr := congrArg (fun z : ℝˣ => (z : ℝ)) he'
  norm_num [r, Units.val_pow_eq_pow_val] at hr

/-- In the division case all rational character norms are determined by the multiplier norm. -/
theorem mem_normOneSubgroup_iff_rationalMultiplier (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (x : AdelicGroupPoints ℚ G) :
    x ∈ normOneSubgroup ℚ G ↔ characterNorm ℚ G D.rationalMultiplier x = 1 := by
  constructor
  · intro hx
    exact (mem_normOneSubgroup ℚ G x).1 hx D.rationalMultiplier
  · intro hx
    have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by
      rw [D.dimension]
      have := D.rank_gt_one
      positivity)
    have hS : IsSplitComponent S :=
      SchemeModel.scalarTorus_isSplitComponent D.rationalBasis σ hD
    let e : rationalCharacters G →+ ℤ :=
      (gmEndEquiv ℚ).toAddMonoidHom.comp (characterRestrict S)
    have he : Function.Injective e := (gmEndEquiv ℚ).injective.comp
      (characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter hG hS)
    let m : rationalCharacters G := Additive.ofMul D.rationalMultiplier
    have hm : e m ≠ 0 := fun h => D.rationalMultiplier_ne_zero (he (h.trans e.map_zero.symm))
    let l : rationalCharacters G →+ ℝ := characterLog ℚ G x
    have hlog : l m = 0 := by
      change Real.log ((characterNorm ℚ G D.rationalMultiplier x : ℝ≥0) : ℝ) = 0
      rw [hx, Units.val_one, NNReal.coe_one, Real.log_one]
    apply (characterLog_eq_zero_iff ℚ G x).1
    apply AddMonoidHom.ext
    intro χ
    change l χ = 0
    have hc : e m • χ = e χ • m := he <| by
      simpa only [map_zsmul, zsmul_eq_mul, Int.cast_id] using mul_comm (e m) (e χ)
    have h := congrArg l hc
    rw [map_zsmul l, map_zsmul l, hlog, smul_zero, zsmul_eq_mul] at h
    exact (mul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hm)

private theorem norm_infiniteRealContinuousAlgEquiv (t : ℝ) :
    ‖RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv t‖ = |t| := by
  rw [InfiniteAdeleRing.norm_def, Fintype.prod_unique]
  change ‖RationalRealAdelicPoints.infiniteRealAlgebraMap t Rat.infinitePlace‖ ^
    Rat.infinitePlace.mult = |t|
  rw [RationalRealAdelicPoints.infiniteRealAlgebraMap_apply_infinitePlace]
  simp only [InfinitePlace.mult, Rat.isReal_infinitePlace, ite_true, pow_one]
  exact (InfinitePlace.Completion.isometryEquivRealOfIsReal
    Rat.isReal_infinitePlace).symm.isometry.norm_map_of_map_zero
      (map_zero AdelicWeilRestriction.realRatCompletion) t

/-- In the concrete adelic charts the multiplier norm is the product of its real and finite
absolute values. -/
theorem characterNorm_rationalMultiplier_eq (x : AdelicGroupPoints ℚ G) :
    let p := D.adelicPointsContinuousEquiv x
    ((characterNorm ℚ G D.rationalMultiplier x : ℝ≥0) : ℝ) =
      |(KottwitzReal.multiplier σ p.1 : ℝ)| * (finiteMultiplierNorm σ p.2 : ℝ) := by
  let e := RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv
  let y := character ℚ G D.rationalMultiplier x
  let Binf := CommAlgCat.of ℚ (InfiniteAdeles ℚ)
  let Bfin := CommAlgCat.of ℚ (FiniteAdeles ℚ)
  let finf := AlgHom.fst ℚ (InfiniteAdeles ℚ) (FiniteAdeles ℚ)
  let ffin := AlgHom.snd ℚ (InfiniteAdeles ℚ) (FiniteAdeles ℚ)
  have hinf : characterUnits ℚ G D.rationalMultiplier Binf (infinite ℚ G x) =
      Units.map finf.toMonoidHom y :=
    characterUnits_naturality ℚ G D.rationalMultiplier (CommAlgCat.ofHom finf) x
  have hfin : characterUnits ℚ G D.rationalMultiplier Bfin (AdelicGroupPoints.finite ℚ G x) =
      Units.map ffin.toMonoidHom y :=
    characterUnits_naturality ℚ G D.rationalMultiplier (CommAlgCat.ofHom ffin) x
  rw [D.characterUnits_rationalMultiplier] at hinf hfin
  change ((IdeleAbsoluteValue.full ℚ y : ℝ≥0) : ℝ) = _
  rw [IdeleAbsoluteValue.full_eq_norms, adelicPointsContinuousEquiv_apply]
  congr 1
  · let gi := SchemeModel.affinePointsContinuousEquiv D.rationalBasis σ (InfiniteAdeles ℚ)
      (infinite ℚ G x)
    have hi : AlgebraInvolution.Points.multiplier σ (InfiniteAdeles ℚ) gi =
        Units.map finf.toMonoidHom y := hinf
    have hr :
        KottwitzReal.multiplier σ (D.infiniteAdelicPointsContinuousEquiv (infinite ℚ G x)) =
          Units.map e.symm.toAlgEquiv.toMonoidHom (Units.map finf.toMonoidHom y) := by
      change AlgebraInvolution.Points.multiplier σ ℝ
        (D.rationalInvolution.pointsMap e.symm.toAlgEquiv.toAlgHom gi) = _
      exact (pointsMap_multiplier σ e.symm.toAlgEquiv.toAlgHom gi).trans
        (congrArg (Units.map e.symm.toAlgEquiv.toMonoidHom) hi)
    rw [hr]
    exact (congrArg (fun z : InfiniteAdeles ℚ => ‖z‖) (e.apply_symm_apply y.val.1)).symm.trans
      (norm_infiniteRealContinuousAlgEquiv _)
  · let gf := D.finiteAdelicPointsContinuousEquiv (AdelicGroupPoints.finite ℚ G x)
    have hf : AlgebraInvolution.Points.multiplier σ (FiniteAdeles ℚ) gf =
        Units.map ffin.toMonoidHom y := hfin
    change ‖y.val.2‖ =
      (IdeleAbsoluteValue.finiteValue ℚ
        (AlgebraInvolution.Points.multiplier σ (FiniteAdeles ℚ) gf) : ℝ)
    rw [IdeleAbsoluteValue.finiteValue_eq_norm, hf]
    rfl

private def normOneMultiplierContinuousEquiv (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    normOneSubgroup ℚ G ≃ₜ* adelicMultiplierNormOne σ :=
  Langlands.QuotientIntegration.subgroupContinuousMulEquiv D.adelicPointsContinuousEquiv _ _
    fun x => by
      rw [mem_adelicMultiplierNormOne, D.mem_normOneSubgroup_iff_rationalMultiplier hD hG,
        ← D.characterNorm_rationalMultiplier_eq]
      exact ⟨fun h => Units.ext (NNReal.coe_injective h), fun h => by rw [h]; rfl⟩

/-- The norm-one adelic group of the rational group scheme is the product of the real
norm-one slice with the finite adelic group. -/
def normOneAdelicPointsContinuousEquiv (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    normOneSubgroup ℚ G ≃ₜ* (normOne σ × D.rationalInvolution.FiniteAdelicPoints) :=
  haveI := D.finite_rat
  (D.normOneMultiplierContinuousEquiv hD hG).trans
    (adelicMultiplierNormOneContinuousEquiv σ).symm

/-- Rational points correspond to the rational diagonal with normalized real component. -/
theorem normOneAdelicPointsContinuousEquiv_rational (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (x : RationalGroupPoints ℚ G) :
    D.normOneAdelicPointsContinuousEquiv hD hG (rationalNormOne ℚ G x) =
      (normalized σ (D.rationalInvolution.diagonalPoints ℝ (D.rationalPointsEquiv x)),
        D.rationalInvolution.finiteAdelicDiagonal (D.rationalPointsEquiv x)) := by
  have := D.finite_rat
  let e := adelicMultiplierNormOneContinuousEquiv σ
  apply e.injective
  change e (e.symm (D.normOneMultiplierContinuousEquiv hD hG (rationalNormOne ℚ G x))) = _
  rw [e.apply_symm_apply]
  apply Subtype.ext
  change D.adelicPointsContinuousEquiv (rational ℚ G x) =
    (adelicMultiplierNormOneEquiv σ _).val
  rw [adelicPointsContinuousEquiv_rational, adelicMultiplierNormOneEquiv_rational]
  rfl

theorem normOneAdelicPointsContinuousEquiv_mem_rationalSubgroup (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (x : normOneSubgroup ℚ G) :
    (D.normOneAdelicPointsContinuousEquiv hD hG x : QuotientPoints σ) ∈
        KottwitzGlobal.rationalSubgroup σ ↔
      x ∈ rationalNormOneSubgroup ℚ G := by
  constructor
  · rintro ⟨g, hg⟩
    let q := D.rationalPointsEquiv.symm g
    refine ⟨q, (D.normOneAdelicPointsContinuousEquiv hD hG).injective ?_⟩
    rw [D.normOneAdelicPointsContinuousEquiv_rational hD hG]
    exact (congrArg (rationalPoint σ) (D.rationalPointsEquiv.apply_symm_apply g)).trans hg
  · rintro ⟨q, rfl⟩
    exact ⟨D.rationalPointsEquiv q, (D.normOneAdelicPointsContinuousEquiv_rational hD hG q).symm⟩

/-- The rational subgroup is discrete in the Harris quotient coordinates. -/
theorem rationalSubgroup_discreteTopology (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    DiscreteTopology (KottwitzGlobal.rationalSubgroup σ) := by
  let e : normOneSubgroup ℚ G ≃ₜ* QuotientPoints σ := D.normOneAdelicPointsContinuousEquiv hD hG
  let eΓ := QuotientIntegration.subgroupContinuousMulEquiv e
    (rationalNormOneSubgroup ℚ G) (KottwitzGlobal.rationalSubgroup σ)
    (D.normOneAdelicPointsContinuousEquiv_mem_rationalSubgroup hD hG)
  let : DiscreteTopology (rationalNormOneSubgroup ℚ G) :=
    rationalNormOneSubgroup_discreteTopology ℚ G
  exact DiscreteTopology.of_continuous_injective eΓ.symm.continuous eΓ.symm.injective

/-- The adelic norm-one equivalence induces a homeomorphism of rational left quotients. -/
def normOneRationalQuotientHomeomorph (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    NormOneRationalQuotient ℚ G ≃ₜ
      QuotientIntegration.LeftQuotient (KottwitzGlobal.rationalSubgroup σ) :=
  haveI := D.finite_rat
  Homeomorph.Quotient.congr (D.normOneAdelicPointsContinuousEquiv hD hG).toHomeomorph
    (by
      intro x y
      rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
      change y * x⁻¹ ∈ rationalNormOneSubgroup ℚ G ↔
        D.normOneAdelicPointsContinuousEquiv hD hG y *
          (D.normOneAdelicPointsContinuousEquiv hD hG x)⁻¹ ∈ KottwitzGlobal.rationalSubgroup σ
      rw [← map_inv, ← _root_.map_mul, D.normOneAdelicPointsContinuousEquiv_mem_rationalSubgroup hD hG])

private theorem scalar_mem_canonicalSubgroup (hD : D.IsDivision) (r : positiveRealScalars) :
    D.adelicPointsContinuousEquiv.symm (scalarPoint σ r.val, 1) ∈ canonicalSubgroup ℚ G := by
  have hr : 0 < (r.val : ℝ) := r.property
  have hunit : Units.mk0 (r.val : ℝ) hr.ne' = r.val := Units.ext rfl
  have hreal : D.realScalar (r.val : ℝ) hr.ne' = scalarPoint σ r.val :=
    congrArg (D.rationalInvolution.baseChange ℝ).scalarSimilitude hunit
  rw [← hreal]
  exact D.adelicPointsContinuousEquiv_symm_realScalar_mem_canonicalSubgroup hD _ hr

set_option maxHeartbeats 600000 in
/-- Removing the canonical positive factor preserves the finite component and the normalized
real point in the concrete adelic charts. -/
theorem canonicalNormOneProjection_chart (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (x : AdelicGroupPoints ℚ G) :
    D.normOneAdelicPointsContinuousEquiv hD hG
        ((canonicalNormOneProjection ℚ G hG).proj x) =
      (normalized σ (D.adelicPointsContinuousEquiv x).1, (D.adelicPointsContinuousEquiv x).2) := by
  have := D.finite_rat
  let e := D.adelicPointsContinuousEquiv
  let ep := D.normOneAdelicPointsContinuousEquiv hD hG
  let p := e x
  let q := (normalized σ p.1, p.2)
  let y := ep.symm q
  let r := adelicScaleRatio σ p
  have hr : r ∈ positiveRealScalars :=
    (positiveRealScalars).mul_mem (scale_mem_positiveRealScalars σ p.1)
      ((positiveRealScalars).inv_mem (finiteScale σ p.2).property)
  let a := e.symm (scalarPoint σ r, 1)
  have ha : a ∈ canonicalSubgroup ℚ G := D.scalar_mem_canonicalSubgroup hD ⟨r, hr⟩
  have hy : e (y : AdelicGroupPoints ℚ G) =
      (scalarPoint σ (finiteScale σ p.2).val * (normalized σ p.1).val, p.2) := by
    change (D.normOneMultiplierContinuousEquiv hD hG y).val = _
    have h := ep.apply_symm_apply q
    change (adelicMultiplierNormOneContinuousEquiv σ).symm
      (D.normOneMultiplierContinuousEquiv hD hG y) = q at h
    exact congrArg Subtype.val
      ((adelicMultiplierNormOneContinuousEquiv σ).symm.injective
        (h.trans ((adelicMultiplierNormOneContinuousEquiv σ).symm_apply_apply q).symm))
  have hxy : a * (y : AdelicGroupPoints ℚ G) = x := by
    apply e.injective
    rw [_root_.map_mul, e.apply_symm_apply, hy]
    refine Prod.ext ?_ (one_mul _)
    change scalarPoint σ r * (scalarPoint σ (finiteScale σ p.2).val * (normalized σ p.1).val) = p.1
    rw [← mul_assoc, ← _root_.map_mul]
    change scalarPoint σ ((scale σ p.1 * (finiteScale σ p.2).val⁻¹) * (finiteScale σ p.2).val) *
      (normalized σ p.1).val = p.1
    rw [inv_mul_cancel_right]
    exact scalarPoint_mul_normalized σ p.1
  let proj := canonicalNormOneProjection ℚ G hG
  have hpa : proj.proj a = 1 :=
    (show a ∈ proj.proj.toMonoidHom.ker from proj.ker_eq.symm ▸ ha)
  change ep (proj.proj x) = q
  rw [← hxy, _root_.map_mul, hpa, one_mul, proj.fixes, ep.apply_symm_apply]

/-- The canonical positive split centre consists exactly of real positive scalars with
identity finite component. -/
theorem mem_canonicalSubgroup_iff_scalar (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (x : AdelicGroupPoints ℚ G) :
    x ∈ canonicalSubgroup ℚ G ↔
      ∃ r : positiveRealScalars, D.adelicPointsContinuousEquiv x = (scalarPoint σ r.val, 1) := by
  constructor
  · intro hx
    let proj := canonicalNormOneProjection ℚ G hG
    have hproj : proj.proj x = 1 :=
      (show x ∈ proj.proj.toMonoidHom.ker from proj.ker_eq.symm ▸ hx)
    have h := D.canonicalNormOneProjection_chart hD hG x
    change D.normOneAdelicPointsContinuousEquiv hD hG (proj.proj x) = _ at h
    rw [hproj, _root_.map_one] at h
    let p := D.adelicPointsContinuousEquiv x
    have hn : normalized σ p.1 = 1 := (congrArg Prod.fst h).symm
    have hf : p.2 = 1 := (congrArg Prod.snd h).symm
    refine ⟨⟨scale σ p.1, scale_mem_positiveRealScalars σ p.1⟩, Prod.ext ?_ hf⟩
    have hr := scalarPoint_mul_normalized σ p.1
    rw [hn, Subgroup.coe_one, mul_one] at hr
    exact hr.symm
  · rintro ⟨r, hr⟩
    rw [← D.adelicPointsContinuousEquiv.symm_apply_apply x, hr]
    exact D.scalar_mem_canonicalSubgroup hD r

local notation "T" => canonicalTorus ℚ G
local notation "j" => canonicalComponent ℚ G

private theorem mem_canonicalSubgroup_positivePoint (a : intrinsicSubgroup ℚ T) :
    positivePointMap ℚ G T j a ∈ canonicalSubgroup ℚ G := by
  rw [canonicalSubgroup_eq_imageSubgroup, ← SetLike.mem_coe, ← range_positivePointMap]
  exact ⟨a, rfl⟩

private def canonicalPositiveScalarHom :
    intrinsicSubgroup ℚ T →* positiveRealScalars :=
  (MonoidHom.fst positiveRealScalars (normOne σ)).comp
    ((splitCentreEquiv σ).symm.toMonoidHom.comp
      ((MonoidHom.fst (D.rationalInvolution.Points ℝ) D.rationalInvolution.FiniteAdelicPoints).comp
        (D.adelicPointsContinuousEquiv.toMonoidHom.comp (positivePointMap ℚ G T j).toMonoidHom)))

private theorem canonicalPositiveScalarHom_apply (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (a : intrinsicSubgroup ℚ T) :
    D.adelicPointsContinuousEquiv (positivePointMap ℚ G T j a) =
      (scalarPoint σ (D.canonicalPositiveScalarHom a).val, 1) := by
  obtain ⟨r, hr⟩ := (D.mem_canonicalSubgroup_iff_scalar hD hG _).1
    (D.mem_canonicalSubgroup_positivePoint a)
  have he : D.canonicalPositiveScalarHom a = r := by
    apply Subtype.ext
    change scale σ (D.adelicPointsContinuousEquiv (positivePointMap ℚ G T j a)).1 = r.val
    rw [hr, scale_scalarPoint]
  rw [he]
  exact hr

set_option maxHeartbeats 600000 in
/-- The intrinsic positive points of the canonical split torus are the positive real
scalars in the concrete similitude chart. -/
def canonicalPositiveRealScalarsEquiv (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    intrinsicSubgroup ℚ T ≃ₜ* positiveRealScalars := by
  let hj := (isSplitComponent_canonicalComponent ℚ G).1.1
  let : IsClosedImmersion (canonicalComponent ℚ G).hom.hom.left := hj.2
  let : IsAffineHom (canonicalTorus ℚ G).toGrp.X.hom := hj.1.isAffineHom
  let : IsAffine (canonicalTorus ℚ G).toGrp.X.left :=
    isAffine_of_isAffineHom (canonicalTorus ℚ G).toGrp.X.hom
  have hm := isClosedEmbedding_positivePointMap ℚ G T j
  let k := D.canonicalPositiveScalarHom
  have hi : Function.Injective k := by
    intro a b hab
    apply hm.injective
    apply D.adelicPointsContinuousEquiv.injective
    rw [D.canonicalPositiveScalarHom_apply hD hG a, D.canonicalPositiveScalarHom_apply hD hG b]
    rw [show D.canonicalPositiveScalarHom a = D.canonicalPositiveScalarHom b from hab]
  have hs : Function.Surjective k := by
    intro r
    have h := D.scalar_mem_canonicalSubgroup hD r
    rw [canonicalSubgroup_eq_imageSubgroup, ← SetLike.mem_coe, ← range_positivePointMap] at h
    obtain ⟨a, ha⟩ := h
    refine ⟨a, Subtype.ext ?_⟩
    change scale σ (D.adelicPointsContinuousEquiv (positivePointMap ℚ G T j a)).1 = r.val
    rw [ha, D.adelicPointsContinuousEquiv.apply_symm_apply, scale_scalarPoint]
  let m := MulEquiv.ofBijective k ⟨hi, hs⟩
  refine ⟨m, ?_, ?_⟩
  · exact (((continuous_scale σ).comp (continuous_fst.comp
      (D.adelicPointsContinuousEquiv.continuous.comp (positivePointMap ℚ G T j).continuous)))).subtype_mk _
  · apply hm.isEmbedding.continuous_iff.mpr
    have h : (positivePointMap ℚ G T j) ∘ m.symm =
        fun r : positiveRealScalars => D.adelicPointsContinuousEquiv.symm (scalarPoint σ r.val, 1) := by
      funext r
      apply D.adelicPointsContinuousEquiv.injective
      rw [Function.comp_apply, D.adelicPointsContinuousEquiv.apply_symm_apply,
        D.canonicalPositiveScalarHom_apply hD hG (m.symm r)]
      exact congrArg (fun s : positiveRealScalars =>
        (scalarPoint σ s.val, (1 : D.rationalInvolution.FiniteAdelicPoints))) (m.apply_symm_apply r)
    change Continuous ((positivePointMap ℚ G T j) ∘ m.symm)
    rw [h]
    exact D.adelicPointsContinuousEquiv.symm.continuous.comp
      (((continuous_scalarPoint σ).comp continuous_subtype_val).prodMk continuous_const)

theorem canonicalPositiveRealScalarsEquiv_chart (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (a : intrinsicSubgroup ℚ T) :
    D.adelicPointsContinuousEquiv (positivePointMap ℚ G T j a) =
      (scalarPoint σ (D.canonicalPositiveRealScalarsEquiv hD hG a).val, 1) :=
  D.canonicalPositiveScalarHom_apply hD hG a

end Langlands.Shimura.CentralSimpleUnitaryData
