import Langlands.Shimura.PEL.HarrisKottwitzGeometricSide
import Langlands.Shimura.Unitary.SimilitudeScalarSplitCentre
import Langlands.Global.AdelicPrincipalQuotientProduct

/-! # The norm-one adelic realization of the Kottwitz quotient -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 1024

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution Langlands.Global Langlands.GroupScheme RestrictionSplitCentre
open KottwitzReal

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)

local notation "G" => D.rationalGroupScheme
local notation "σ" => D.rationalInvolution
local notation "H" => KottwitzGlobal.QuotientPoints σ
local notation "N₁" => AdelicGroupPoints.normOneSubgroup ℚ G
local notation "T₀" => canonicalTorus ℚ G
local notation "A₀" => PositiveRealTorus.intrinsicSubgroup ℚ T₀

/-- Quotient by the positive real scalars, using the normalized real component. -/
def kottwitzQuotientProjection : AdelicGroupPoints ℚ G →ₜ* H where
  toMonoidHom := (((KottwitzGlobal.normalizedHom σ).comp (MonoidHom.fst _ _)).prod
    (MonoidHom.snd _ _)).comp D.adelicPointsContinuousEquiv.toMonoidHom
  continuous_toFun := by
    have := D.finite_rat
    exact ((continuous_normalized σ).prodMap continuous_id).comp
      D.adelicPointsContinuousEquiv.continuous

@[simp] theorem kottwitzQuotientProjection_apply (g : AdelicGroupPoints ℚ G) :
    D.kottwitzQuotientProjection g =
      (normalized σ (D.adelicPointsContinuousEquiv g).1,
        (D.adelicPointsContinuousEquiv g).2) := rfl

omit [IsScalarTower ℚ K A] in
private theorem normalized_scalarPoint (r : positiveRealScalars) :
    normalized σ (scalarPoint σ r.val) = 1 := by
  simpa only [OneMemClass.coe_one, mul_one] using
    normalized_scalarPoint_mul_normOne σ r 1

private theorem scalarTorusPoint_components
    (y : AdelicGroupPoints ℚ (Gm (Spec (CommRingCat.of ℚ))).toGrp)
    (hy : y ∈ PositiveRealTorus.intrinsicSubgroup ℚ (Gm (Spec (CommRingCat.of ℚ)))) :
    ∃ r : positiveRealScalars,
      D.adelicPointsContinuousEquiv (y ≫ (SchemeModel.scalarTorus D.rationalBasis σ).hom.hom) =
        (scalarPoint σ r.val, 1) := by
  have hy' := (PositiveRealTorus.mem_intrinsicSubgroup_iff ℚ _ _).mp hy
    (𝟙 (Gm (Spec (CommRingCat.of ℚ))))
  obtain ⟨t, ht⟩ := hy'
  change PositiveRealIdeles.full ℚ t =
    Gm.affineUnitsEquiv (CommRingCat.of ℚ) (CommAlgCat.of ℚ (Adeles ℚ)) (y ≫ 𝟙 _) at ht
  rw [Category.comp_id] at ht
  let r : ℝˣ := Units.map NNReal.toRealHom.toMonoidHom t
  have hr : 0 < (r : ℝ) := by
    change 0 < ((t : ℝ≥0) : ℝ)
    exact_mod_cast pos_of_ne_zero t.ne_zero
  refine ⟨⟨r, hr⟩, ?_⟩
  let x : AdelicGroupPoints ℚ G := y ≫ (SchemeModel.scalarTorus D.rationalBasis σ).hom.hom
  have hA : SchemeModel.affinePointsEquiv D.rationalBasis σ (CommAlgCat.of ℚ (Adeles ℚ)) x =
      ((σ).baseChange (Adeles ℚ)).scalarSimilitude (PositiveRealIdeles.full ℚ t) := by
    exact (SchemeModel.affinePointsEquiv_scalarTorus σ D.rationalBasis _ y).trans
      (congrArg ((σ).baseChange (Adeles ℚ)).scalarSimilitude ht.symm)
  have hmap {T : CommAlgCat ℚ} (f : CommAlgCat.of ℚ (Adeles ℚ) ⟶ T) :
      SchemeModel.affinePointsEquiv D.rationalBasis σ T ((G).affinePointMap f x) =
        (σ).pointsMap f.hom (((σ).baseChange (Adeles ℚ)).scalarSimilitude
          (PositiveRealIdeles.full ℚ t)) := by
    exact (SchemeModel.affinePointsEquiv_naturality D.rationalBasis σ f x).trans
      (congrArg ((σ).pointsMap f.hom) hA)
  change D.adelicPointsContinuousEquiv x = _
  rw [adelicPointsContinuousEquiv_apply]
  apply Prod.ext
  · have := D.finite_rat
    change (σ).pointsMap
      RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm.toAlgEquiv.toAlgHom
      (SchemeModel.affinePointsEquiv D.rationalBasis σ (CommAlgCat.of ℚ (InfiniteAdeles ℚ))
        ((G).affinePointMap (CommAlgCat.ofHom (X := Adeles ℚ)
          (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))) x)) = _
    rw [hmap, pointsMap_scalarSimilitude, pointsMap_scalarSimilitude]
    change ((σ).baseChange ℝ).scalarSimilitude _ = ((σ).baseChange ℝ).scalarSimilitude r
    congr 1
    apply Units.ext
    change RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm
      (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
        (PositiveRealIdeles.full ℚ t).val) = (r : ℝ)
    have hinf : AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ)
        (PositiveRealIdeles.full ℚ t).val =
          RationalRealAdelicPoints.infiniteRealAlgebraMap (r : ℝ) := by
      funext v
      have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
      subst v
      rw [RationalRealAdelicPoints.infiniteRealAlgebraMap_apply_infinitePlace]
      change PositiveRealIdeles.realEmbedding ℚ Rat.infinitePlace (r : ℝ) = _
      rw [PositiveRealIdeles.realEmbedding, dite_eq_left Rat.isReal_infinitePlace]
      rfl
    rw [hinf]
    exact RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv.symm_apply_apply (r : ℝ)
  · change SchemeModel.affinePointsEquiv D.rationalBasis σ (CommAlgCat.of ℚ (FiniteAdeles ℚ))
      ((G).affinePointMap (CommAlgCat.ofHom (X := Adeles ℚ)
        (AlgHom.snd ℚ (InfiniteAdeleRing ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ))) x) = 1
    rw [hmap, pointsMap_scalarSimilitude]
    have hfin : Units.map (AlgHom.snd ℚ (InfiniteAdeleRing ℚ)
        (FiniteAdeleRing (𝓞 ℚ) ℚ)).toRingHom.toMonoidHom (PositiveRealIdeles.full ℚ t) = 1 :=
      Units.ext rfl
    exact (congrArg ((σ).baseChange (FiniteAdeles ℚ)).scalarSimilitude hfin).trans
      (_root_.map_one _)

/-- For a division datum the kernel is the canonical positive split centre. -/
theorem kottwitzQuotientProjection_ker (hD : D.IsDivision) :
    D.kottwitzQuotientProjection.toMonoidHom.ker = canonicalSubgroup ℚ G := by
  apply le_antisymm
  · intro x hx
    let g := D.adelicPointsContinuousEquiv x
    change D.kottwitzQuotientProjection x = 1 at hx
    have h₁ : normalized σ g.1 = 1 := congrArg (fun p : H => p.1) hx
    have h₂ : g.2 = 1 := congrArg (fun p : H => p.2) hx
    have hg : scalarPoint σ (scale σ g.1) = g.1 := by
      have hf := scalarPoint_mul_normalized σ g.1
      rw [h₁, OneMemClass.coe_one, mul_one] at hf
      exact hf
    have hpos : 0 < (scale σ g.1 : ℝ) := scale_mem_positiveRealScalars σ g.1
    have hs : D.realScalar (scale σ g.1 : ℝ) hpos.ne' = scalarPoint σ (scale σ g.1) := by
      change ((σ).baseChange ℝ).scalarSimilitude (Units.mk0 (scale σ g.1 : ℝ) hpos.ne') =
        ((σ).baseChange ℝ).scalarSimilitude (scale σ g.1)
      congr 1
    have he : x = D.adelicPointsContinuousEquiv.symm
        (D.realScalar (scale σ g.1 : ℝ) hpos.ne', 1) := by
      apply D.adelicPointsContinuousEquiv.injective
      rw [ContinuousMulEquiv.apply_symm_apply, hs, hg]
      exact Prod.ext rfl h₂
    rw [he]
    exact D.adelicPointsContinuousEquiv_symm_realScalar_mem_canonicalSubgroup hD _ hpos
  · have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by
      rw [D.dimension]
      have := D.rank_gt_one
      positivity)
    rw [← imageSubgroup_eq_canonicalSubgroup
      (SchemeModel.scalarTorus_isSplitComponent D.rationalBasis σ hD)]
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨r, hr⟩ := D.scalarTorusPoint_components y hy
    change (normalized σ (D.adelicPointsContinuousEquiv
      (y ≫ (SchemeModel.scalarTorus D.rationalBasis σ).hom.hom)).1,
      (D.adelicPointsContinuousEquiv (y ≫ (SchemeModel.scalarTorus D.rationalBasis σ).hom.hom)).2) =
      (1, 1)
    rw [hr, normalized_scalarPoint]

/-- The canonical adelic norm-one group maps homeomorphically to the Kottwitz quotient. -/
def kottwitzNormOneEquiv (hD : D.IsDivision) (hG : IsConnectedReductive G) : N₁ ≃ₜ* H := by
  let p := D.kottwitzQuotientProjection
  let d := intrinsicNormOneDecomposition ℚ G hG
  let c := positiveCentreEquiv ℚ G hG
  let s : H → AdelicGroupPoints ℚ G := fun z => D.adelicPointsContinuousEquiv.symm (z.1.val, z.2)
  have hs (z : H) : p (s z) = z := by
    change (normalized σ (D.adelicPointsContinuousEquiv (s z)).1,
      (D.adelicPointsContinuousEquiv (s z)).2) = z
    simp only [s, ContinuousMulEquiv.apply_symm_apply]
    apply Prod.ext
    · simpa only [OneMemClass.coe_one, _root_.map_one, one_mul] using
        normalized_scalarPoint_mul_normOne σ (1 : positiveRealScalars) z.1
    · rfl
  have hd (a : A₀ × N₁) : p (d a) = p a.2.val := by
    change p (intrinsicNormOneDecomposition ℚ G hG a) = _
    rw [intrinsicNormOneDecomposition_apply, _root_.map_mul]
    have ha : (c a.1).val ∈ p.toMonoidHom.ker := by
      rw [D.kottwitzQuotientProjection_ker hD]
      exact (c a.1).property
    change p (PositiveRealTorus.positivePointMap ℚ G T₀ (canonicalComponent ℚ G) a.1) = 1 at ha
    rw [ha, one_mul]
  have hinj : Function.Injective (fun y : N₁ => p y.val) := by
    intro u v huv
    change p u.val = p v.val at huv
    have hmem : (u * v⁻¹).val ∈ p.toMonoidHom.ker := by
      change p (u.val * v.val⁻¹) = 1
      rw [_root_.map_mul, _root_.map_inv, huv, mul_inv_cancel]
    rw [D.kottwitzQuotientProjection_ker hD] at hmem
    let z : canonicalSubgroup ℚ G := ⟨(u * v⁻¹).val, hmem⟩
    have he : d (1, u * v⁻¹) = d (c.symm z, 1) := by
      simp only [d, intrinsicNormOneDecomposition_apply, _root_.map_one, one_mul,
        OneMemClass.coe_one, mul_one, ← positiveCentreEquiv_coe ℚ G hG]
      change z.val = (c (c.symm z)).val
      rw [ContinuousMulEquiv.apply_symm_apply]
    exact mul_inv_eq_one.mp (congrArg Prod.snd (d.injective he))
  have hr (z : H) : p ((d.symm (s z)).2).val = z := by
    rw [← hd, ContinuousMulEquiv.apply_symm_apply, hs]
  have hl (y : N₁) : (d.symm (s (p y.val))).2 = y := by
    apply hinj
    exact hr (p y.val)
  exact
    { toFun := fun y => p y.val
      invFun := fun z => (d.symm (s z)).2
      left_inv := hl
      right_inv := hr
      map_mul' := fun u v => _root_.map_mul p u.val v.val
      continuous_toFun := p.continuous.comp continuous_subtype_val
      continuous_invFun := continuous_snd.comp (d.symm.continuous.comp
        (D.adelicPointsContinuousEquiv.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))) }

@[simp] theorem kottwitzNormOneEquiv_apply (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (g : N₁) : D.kottwitzNormOneEquiv hD hG g = D.kottwitzQuotientProjection g.val := rfl

/-- The norm-one comparison sends rational points to their normalized diagonal images. -/
theorem kottwitzNormOneEquiv_rational (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (x : RationalGroupPoints ℚ G) :
    D.kottwitzNormOneEquiv hD hG (AdelicGroupPoints.rationalNormOne ℚ G x) =
      KottwitzGlobal.rationalPoint σ (D.rationalPointsEquiv x) := by
  rw [kottwitzNormOneEquiv_apply, AdelicGroupPoints.rationalNormOne_val,
    kottwitzQuotientProjection_apply, adelicPointsContinuousEquiv_rational]
  rfl

/-- Membership in the two rational subgroups agrees under the comparison. -/
theorem kottwitzNormOneEquiv_mem_rational (hD : D.IsDivision) (hG : IsConnectedReductive G)
    (g : N₁) : D.kottwitzNormOneEquiv hD hG g ∈ KottwitzGlobal.rationalSubgroup σ ↔
      g ∈ AdelicGroupPoints.rationalNormOneSubgroup ℚ G := by
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨D.rationalPointsEquiv.symm x, (D.kottwitzNormOneEquiv hD hG).injective ?_⟩
    rw [kottwitzNormOneEquiv_rational, MulEquiv.apply_symm_apply, hx]
  · rintro ⟨x, rfl⟩
    exact ⟨D.rationalPointsEquiv x, (D.kottwitzNormOneEquiv_rational hD hG x).symm⟩

/-- The comparison induces a homeomorphism of rational left quotients. -/
def kottwitzNormOneQuotientHomeomorph (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    AdelicGroupPoints.NormOneRationalQuotient ℚ G ≃ₜ
      LeftCosetSpace (KottwitzGlobal.rationalSubgroup σ) :=
  Homeomorph.Quotient.congr (D.kottwitzNormOneEquiv hD hG).toHomeomorph (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
    change y * x⁻¹ ∈ AdelicGroupPoints.rationalNormOneSubgroup ℚ G ↔
      D.kottwitzNormOneEquiv hD hG y * (D.kottwitzNormOneEquiv hD hG x)⁻¹ ∈
        KottwitzGlobal.rationalSubgroup σ
    rw [← _root_.map_inv, ← _root_.map_mul]
    exact (D.kottwitzNormOneEquiv_mem_rational hD hG _).symm)

@[simp] theorem kottwitzNormOneQuotientHomeomorph_mk (hD : D.IsDivision)
    (hG : IsConnectedReductive G) (g : N₁) :
    D.kottwitzNormOneQuotientHomeomorph hD hG
        (LeftCosetSpace.mk (AdelicGroupPoints.rationalNormOneSubgroup ℚ G) g) =
      LeftCosetSpace.mk (KottwitzGlobal.rationalSubgroup σ) (D.kottwitzNormOneEquiv hD hG g) := rfl

/-- The rational Kottwitz quotient of a division datum is compact. -/
theorem kottwitzQuotient_compact (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    CompactSpace (LeftCosetSpace (KottwitzGlobal.rationalSubgroup σ)) := by
  let := (D.compactNormOneRationalQuotients hD).2
  exact (D.kottwitzNormOneQuotientHomeomorph hD hG).compactSpace

/-- The rational subgroup is discrete in the Kottwitz quotient group. -/
theorem kottwitzRationalSubgroup_discrete (hD : D.IsDivision) (hG : IsConnectedReductive G) :
    DiscreteTopology (KottwitzGlobal.rationalSubgroup σ) := by
  let e := Langlands.QuotientIntegration.subgroupContinuousMulEquiv
    (D.kottwitzNormOneEquiv hD hG) (AdelicGroupPoints.rationalNormOneSubgroup ℚ G)
    (KottwitzGlobal.rationalSubgroup σ) (D.kottwitzNormOneEquiv_mem_rational hD hG)
  exact DiscreteTopology.of_continuous_injective e.symm.continuous e.symm.injective

end Langlands.Shimura.CentralSimpleUnitaryData
