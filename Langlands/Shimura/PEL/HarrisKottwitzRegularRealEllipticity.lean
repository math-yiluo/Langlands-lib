import Langlands.GroupScheme.Rational.CompactKernelCentrality
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.ScalarExtensionTopology
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealCentralizer
import Langlands.Shimura.PEL.HarrisKottwitzRegularRealMaximalTorus
import Langlands.Shimura.Unitary.SimilitudeAffinePointTopology

/-! # Algebraic and spectral ellipticity for regular Harris similitudes -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.SemiCartesianMonoidalCategory NumberField Topology
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj

set_option quotPrecheck false

namespace Langlands.Shimura.PEL.KottwitzPointCount

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra E A] [Algebra K A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => D.rationalGroupScheme
local notation "b" => baseMap ℚ ℝ
local notation "B" => GroupScheme.baseChange b
local notation "Gℝ" => baseChanged ℚ ℝ G
local notation "M₀" => Gm (Spec (CommRingCat.of ℚ))
local notation "M" => (CommGroupScheme.baseChange b).obj M₀
local notation "m" => (B).map D.rationalMultiplier
local notation "a" => AlgebraInvolution.SchemeModel.scalarTorus D.rationalBasis σ

omit [IsScalarTower E K A] in
private theorem scalarTorus_multiplier :
    a ≫ D.rationalMultiplier = powerHom (M₀).toGrp 2 := by
  apply hom_ext_points
  intro U x
  apply (Gm.pointsEquiv _ U).injective
  rw [Grp.comp_hom_hom, ← Category.assoc, powerHom_points, map_pow]
  rw [show D.rationalMultiplier = AlgebraInvolution.SchemeModel.multiplier D.rationalBasis σ
    from rfl, AlgebraInvolution.SchemeModel.multiplier_points]
  change ((σ).baseChange ((algΓ (CommRingCat.of ℚ)).obj U).unop).multiplier
    (AlgebraInvolution.SchemeModel.pointsEquiv D.rationalBasis σ U
      (x ≫ (a).hom.hom)) = _
  rw [AlgebraInvolution.SchemeModel.scalarTorus_points]
  rfl

private def realSimilitudeEquiv :
    letI : TopologicalSpace (rationalPoints Gℝ) := rationalPointTopology ℝ (Gℝ).X
    rationalPoints Gℝ ≃ₜ* (σ).Points ℝ := by
  let : TopologicalSpace (rationalPoints Gℝ) := rationalPointTopology ℝ (Gℝ).X
  let : TopologicalSpace ((G).affinePoints (CommAlgCat.of ℚ ℝ)) :=
    (G).affinePointsTopologicalSpace _
  exact (baseChangeCoeffContinuousMulEquiv ℚ ℝ G).trans
    (AlgebraInvolution.SchemeModel.affinePointsContinuousEquiv D.rationalBasis σ ℝ)

omit [IsScalarTower E K A] in
private theorem realSimilitudeEquiv_section (gamma : (σ).similitudes) :
    realSimilitudeEquiv D (baseChangeBasePoint b G (rationalSchemePoint D gamma)) =
      (σ).diagonalPoints ℝ gamma := by
  change D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ)
    (baseChangeCoeffEquiv ℚ ℝ G (baseChangeBasePoint b G (rationalSchemePoint D gamma))) = _
  rw [← rationalExtend_eq_baseChangeBasePoint, baseChangeCoeffEquiv_rationalExtend]
  let f : CommAlgCat.of ℚ ℚ ⟶ CommAlgCat.of ℚ ℝ := CommAlgCat.ofHom (Algebra.ofId ℚ ℝ)
  unfold rationalSchemePoint
  rw [MulEquiv.apply_symm_apply]
  let e := D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℚ)
  let x := (σ).diagonalPoints ℚ gamma
  exact (D.rationalAffinePointsEquiv_naturality f (e.symm x)).trans
    ((congrArg ((σ).baseChangeMap f) (e.apply_symm_apply x)).trans
      ((σ).pointsMap_diagonalPoints f.hom gamma))

private theorem compact_real_multiplier_kernel
    {T : CommGroupScheme (Spec (CommRingCat.of ℝ))} (i : T.toGrp ⟶ Gℝ)
    (gamma : (σ).similitudes)
    (hi : IsClosedSubgroup i)
    (hrep : SubgroupFunctor.range i =
      (Gℝ).pointCentralizer (baseChangeBasePoint b G (rationalSchemePoint D gamma)))
    (hgamma : KottwitzReal.IsRegularSemisimple D C ((σ).diagonalPoints ℝ gamma))
    (he : KottwitzReal.IsElliptic D C ((σ).diagonalPoints ℝ gamma))
    [IsAffine (kernel (i ≫ m)).X.left] :
    HasCompactRealPoints (kernel (i ≫ m)) := by
  let L : GroupScheme (Spec (CommRingCat.of ℝ)) := kernel (i ≫ m)
  let j : L ⟶ Gℝ := kernelι (i ≫ m) ≫ i
  let : IsClosedImmersion j.hom.hom.left :=
    IsClosedSubgroup.comp (kernelι_isClosedImmersion _) hi
  let : TopologicalSpace (rationalPoints L) := rationalPointTopology ℝ L.X
  let : TopologicalSpace (rationalPoints Gℝ) := rationalPointTopology ℝ (Gℝ).X
  let e := realSimilitudeEquiv D
  let f : rationalPoints L → (σ).Points ℝ := fun x => e (rationalPoints.map j x)
  have hf : IsClosedEmbedding f := e.toHomeomorph.isClosedEmbedding.comp
    (isClosedEmbedding_rationalPointMap ℝ j.hom.hom)
  let S := KottwitzReal.sliceCentralizer D ((σ).diagonalPoints ℝ gamma)
  have hS := (KottwitzReal.isCompact_sliceCentralizer_of_isRegularElliptic D C hgamma he).image
    (continuous_subtype_val : Continuous ((↑) : KottwitzReal.normOne σ → (σ).Points ℝ))
  have hpre : f ⁻¹' (Subtype.val '' (S : Set (KottwitzReal.normOne σ))) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let y := rationalPoints.map (kernelι (i ≫ m)) x
    have hxy : rationalPoints.map j x = rationalPoints.map i y := by
      simp only [j, y, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    have hν : rationalPoints.map m (rationalPoints.map j x) = 1 := by
      have h := (kernelPointsEquiv (i ≫ m) _ x).property
      change rationalPoints.map (i ≫ m) y = 1 at h
      rw [hxy]
      simpa only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc] using h
    have hmul : KottwitzReal.multiplier σ (f x) = 1 := by
      have h := baseChangeCoeffEquiv_map ℚ ℝ D.rationalMultiplier (rationalPoints.map j x)
      rw [hν, map_one] at h
      change ((σ).baseChange (CommAlgCat.of ℚ ℝ)).multiplier
        (D.rationalAffinePointsEquiv (CommAlgCat.of ℚ ℝ)
          (baseChangeCoeffEquiv ℚ ℝ G (rationalPoints.map j x))) = 1
      rw [← D.rationalMultiplier_characterUnits]
      change Gm.affineUnitsEquiv _ _
        ((G).affinePointsTarget D.rationalMultiplier _ (baseChangeCoeffEquiv ℚ ℝ G
          (rationalPoints.map j x))) = 1
      rw [← h, map_one]
    have hcomm : Commute (f x) ((σ).diagonalPoints ℝ gamma) := by
      have hmem : rationalPoints.map j x ∈ (SubgroupFunctor.range i).carrier _ :=
        SubgroupFunctor.mem_range.mpr ⟨y, hxy.symm⟩
      rw [hrep, mem_pointCentralizer] at hmem
      have hunit : toUnit (Over.mk (𝟙 (Spec (CommRingCat.of ℝ)))) = 𝟙 _ :=
        toUnit_unique _ _
      rw [hunit, Category.id_comp] at hmem
      rw [← realSimilitudeEquiv_section D gamma]
      exact (show Commute (rationalPoints.map j x) _ from hmem).map e.toMulEquiv
    let z : KottwitzReal.normOne σ := ⟨f x, by
      change (KottwitzReal.multiplier σ (f x)) ^ 2 = 1
      rw [hmul, one_pow]⟩
    exact ⟨z, (KottwitzReal.mem_sliceCentralizer_iff_commute D).mpr hcomm, rfl⟩
  have hc := hf.isCompact_preimage hS
  rw [hpre] at hc
  let : TopologicalSpace (L.affinePoints (CommAlgCat.of ℝ ℝ)) :=
    L.affinePointsTopologicalSpace _
  change IsCompact (Set.univ : Set (L.affinePoints (CommAlgCat.of ℝ ℝ)))
  simpa only [Set.image_univ, Set.range_eq_univ.mpr (rationalPointsAffineHomeomorph L).surjective] using
    hc.image (rationalPointsAffineHomeomorph L).continuous

/-- A regular rational Harris similitude lies in an elliptic maximal real torus
exactly when the eigenvalue norm condition holds in every real chart. -/
def RegularRealEllipticityStatement {E K A : Type} [Field E] [NumberField E]
    [IsTotallyReal E] [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra E A] [Algebra K A]
    [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
    {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) : Prop :=
  ∀ gamma, IsRegularRational D gamma →
    (IsElliptic D gamma ↔ KottwitzReal.IsElliptic D C (D.rationalInvolution.diagonalPoints ℝ gamma))

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The compact multiplier kernel of the real centralizer forces every split
subtorus of the centralizer to be central in the ambient similitude group. -/
theorem regularRealEllipticity : RegularRealEllipticityStatement D C := by
  intro gamma hgamma
  refine ⟨spectralEllipticity_of_isElliptic D C gamma, ?_⟩
  intro he
  obtain ⟨T, i, hi, hrep, t, ht⟩ := regularRealMaximalTorus D C gamma hgamma
  let : IsClosedImmersion i.hom.hom.left := hi.2.1
  let : Mono i.hom.hom.left := hi.2.1.mono
  have hrepresented : ((Gℝ).pointCentralizer
      (baseChangeBasePoint b G (rationalSchemePoint D gamma))).IsRepresentedBy i :=
    ⟨Over.mono_of_mono_left _, hrep⟩
  have hcentral : IsCentral ((B).map a) :=
    (AlgebraInvolution.SchemeModel.scalarTorus_isCentral D.rationalBasis σ).baseChange b
  have hle : SubgroupFunctor.range ((B).map a) ≤
      (Gℝ).pointCentralizer (baseChangeBasePoint b G (rationalSchemePoint D gamma)) := by
    intro U x hx
    obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    exact ((Gℝ).mem_pointCentralizer _ _).mpr
      (commute_of_mem_center (hcentral U u) _).eq
  let s : M ⟶ T := Additive.ofMul (hrepresented.factorHom ((B).map a) hle)
  have hs : CommGroupScheme.groupHom s ≫ i = (B).map a :=
    hrepresented.factorHom_comp ((B).map a) hle
  have hsquare : s ≫ (Additive.ofMul (i ≫ m) : T ⟶ M) = (2 : ℤ) • 𝟙 M := by
    apply Additive.toMul.injective
    change (CommGroupScheme.groupHom s) ≫ i ≫ m =
      CommGroupScheme.groupHom ((2 : ℤ) • 𝟙 M)
    have hpow : (B).map a ≫ m = powerHom (M).toGrp 2 := by
      calc
        _ = (B).map (a ≫ D.rationalMultiplier) := ((B).map_comp _ _).symm
        _ = _ := by
          rw [scalarTorus_multiplier, baseChange_powerHom]
          rfl
    rw [← Category.assoc, hs, hpow]
    apply hom_ext_points
    intro U x
    rw [powerHom_points, comp_groupHom_zsmul]
    change x ^ (2 : ℕ) = (x ≫ 𝟙 _) ^ (2 : ℤ)
    rw [Category.comp_id]
    exact (zpow_natCast x (2 : ℕ)).symm
  let : IsAffineHom T.X.hom := hi.1.isConnectedReductive_of_fieldSplitting.isAffineHom
  let : IsClosedImmersion (kernelι (i ≫ m)).hom.hom.left := kernelι_isClosedImmersion _
  let : IsAffineHom (kernel (i ≫ m)).X.hom := by
    rw [← Over.w (kernelι (i ≫ m)).hom.hom]
    infer_instance
  let : IsAffine (kernel (i ≫ m)).X.left := isAffine_of_isAffineHom (kernel (i ≫ m)).X.hom
  have hc := compact_real_multiplier_kernel D C i gamma hi.2.1 hrep
    ((KottwitzGlobal.rationalRegularityInCharts D gamma hgamma).1 C) he
  refine ⟨T, i, hi, ?_, t, ht⟩
  intro S j hj
  exact compactKernelCentrality T M Gℝ i m s (by rwa [hs]) hsquare hc S (Additive.ofMul j) hj.1

end Langlands.Shimura.PEL.KottwitzPointCount
