import Langlands.Representation.Exponents.TemperedNecessity
import Langlands.Representation.Exponents.CasselmanSufficiencyReduction

/-! # Central exponent and modulus bounds along standard uniformizer rays -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TensorProduct
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.DynamicUnipotentContainment

namespace Langlands.Jacquet

/-- A contraction of a nontrivial radical gives strict growth of the inverse
half modulus as soon as the compact open subgroup misses a radical point. -/
theorem one_lt_norm_inverseHalf_of_excluded {Γ : Type u} [Group Γ] [TopologicalSpace Γ]
    [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
    {K : OpenSubgroup Γ} (hK : IsCompact (K : Set Γ))
    {N M O : Subgroup Γ} (hN : IsClosed (N : Set Γ)) (hM : M ≤ Subgroup.normalizer N)
    (m : M) (h : IsIwahoriContraction K N M O m.val) {x : Γ} (hx : x ∈ N) (hxK : x ∉ K) :
    1 < ‖(HaarModulus.closedInverseHalfCharacter N hN M hM m : ℂ)‖ := by
  have hi : 1 < iwahoriIndex K N m.val := by
    by_contra hle
    have hne := iwahoriIndex_ne_zero hK hN (hM m.2)
    have he : iwahoriIndex K N m.val = 1 := by omega
    have hl : K.toSubgroup ⊓ N ≤ conjRadicalPiece K N m.val := Subgroup.relIndex_eq_one.mp he
    obtain ⟨j, hj⟩ := h.exhaust x hx
    have hm : m.val ^ j * x * (m.val ^ j)⁻¹ ∈ K.toSubgroup ⊓ N :=
      ⟨hj, (Subgroup.mem_normalizer_iff.mp (hM (M.pow_mem m.2 j)) x).mp hx⟩
    clear hj
    apply hxK
    induction j with
    | zero => simpa using hm.1
    | succ j ih =>
      obtain ⟨y, hy, heq⟩ := mem_conjRadicalPiece.mp (hl hm)
      apply ih
      have : m.val ^ j * x * (m.val ^ j)⁻¹ = y := by
        calc
          _ = m.val⁻¹ * (m.val ^ (j+1) * x * (m.val ^ (j+1))⁻¹) * m.val := by group
          _ = y := by rw [← heq]; group
      rwa [this]
  have hr : (1 : ℝ) < (iwahoriIndex K N m.val : ℝ) := by exact_mod_cast hi
  rw [← norm_closedInverseHalfCharacter_sq hK hN M hM m h.upper] at hr
  by_contra! hle
  exact hr.not_ge (pow_le_one₀ (norm_nonneg _) hle)

end Langlands.Jacquet

namespace Langlands.Aubert.General.RationalPointFamily

open GroupScheme RealTorusSpace RepresentedParabolic ParabolicRootPresentation

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] [T2Space k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i)
  (ν : cocharacterLattice T) (hν : IsGenericCocharacter i ν)

local instance analyticRayPointTopology : TopologicalSpace (rationalPoints G) := pointTopology

variable [LocallyCompactSpace (rationalPoints G)] [NonarchimedeanGroup (rationalPoints G)]
  (J : Finset (SimpleRoot i ν)) (x : cocharacterLattice T)
  (hstd : IsStandardCocharacter i ν (rootSet i ν J) x)
  (hU : IsClosed (unipotent i ν J : Set (rationalPoints G)))
  (z : Subgroup.center (levi i ν J))
  (hz : ((z : levi i ν J) : rationalPoints G) = uniformizerPowers i (.ofAdd x))

omit [T2Space k] [IsAffineHom G.X.hom] [LocallyCompactSpace (rationalPoints G)]
    [NonarchimedeanGroup (rationalPoints G)] in
theorem uniformizerPowers_eq_cocharPoint :
    uniformizerPowers i (.ofAdd x) = cocharPoint (CommGroupScheme.groupHom x ≫ i)
      (SplitTorusValuation.uniformizerUnit k) := by
  rw [cocharPoint_eq]
  simp only [uniformizerPowers, MonoidHom.comp_apply, Plancherel.RenardCartan.uniformizerSection_apply,
    CocharacterUniformizer.cocharacterPoints, MulEquiv.coe_toMonoidHom, rationalPoints.map_apply,
    Grp.comp_hom_hom, Category.assoc]

include hG hi hν hstd hz in
/-- On a proper standard ray the inverse half modulus is strictly larger than one. -/
theorem one_lt_norm_inverseHalf_standard (hout : ∃ β, β ∉ J) :
    1 < ‖(HaarModulus.closedInverseHalfCharacter (unipotent i ν J) hU
      (levi i ν J) (levi_le_normalizer i ν J) z.val : ℂ)‖ := by
  have := hG.smooth
  have := hG.isSeparated
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : T2Space (rationalPoints G) := rationalPoint_t2Space k G
  let χd := CommGroupScheme.groupHom x ≫ i
  obtain ⟨-, hL, hN⟩ := (standardCocharacter k G hG T i hi ν hν _
    (rootSet_subset i ν J)).2 x hstd
  have eN : unipotent i ν J = (Dynamic.unipotent χd).carrier (Over.mk (𝟙 _)) :=
    congrArg (fun F : SubgroupFunctor G => F.carrier (Over.mk (𝟙 _))) hN
  have eL : levi i ν J = (Dynamic.centralizer χd).carrier (Over.mk (𝟙 _)) :=
    congrArg (fun F : SubgroupFunctor G => F.carrier (Over.mk (𝟙 _))) hL
  obtain ⟨β, hβ⟩ := hout
  obtain ⟨y, hy, hy1⟩ := RelativeRoot.exists_rootPoint_actual hi.isSplitSubtorus.1 i β.2.1.1
  have hyU : y ∈ unipotent i ν J := by
    rw [eN]
    exact RelativeRoot.subgroup_le_dynamicUnipotent i x
      (hstd.2.2 β.val β.2 (fun h => hβ ((val_mem_rootSet i ν J β).mp h))) _ hy
  have hb := cocharPoint_oppositeBasis hG χd (SplitTorusValuation.uniformizerUnit k)
    (SplitTorusValuation.tendsto_uniformizerUnit_pow_zero k)
  have he : ((z : levi i ν J) : rationalPoints G) = cocharPoint χd
      (SplitTorusValuation.uniformizerUnit k) := hz.trans (uniformizerPowers_eq_cocharPoint i x)
  rw [← eN, ← eL, ← he] at hb
  obtain ⟨K, hK, hKy, hcon, -⟩ := hb ({y}ᶜ) isClosed_singleton.isOpen_compl
    (show (1 : rationalPoints G) ≠ y from Ne.symm hy1)
  exact Jacquet.one_lt_norm_inverseHalf_of_excluded hK hU (levi_le_normalizer i ν J)
    z.val hcon hyU (fun h => hKy h rfl)

set_option maxHeartbeats 800000 in
include hi hν hstd hz in
/-- Restrict the actual Levi-center exponent to the split component and test
it on the standard lift of the given cocharacter. -/
theorem norm_centralExponent_le_one_standard
    (π : SmoothRep.{0, u, v} ℂ (rationalPoints G)) (ht : IsNormalizedExponentTempered hG π)
    (χ : Subgroup.center (levi i ν J) →* ℂˣ)
    (hχ : IsCentralExponent ((normalizedJacquetFunctor (unipotent i ν J) (levi i ν J)
      hU (levi_le_normalizer i ν J)).obj π).representation χ) :
    ‖(χ z : ℂ)‖ ≤ 1 := by
  have := hG.smooth
  have hgeom := standard_representatives_geometric_of_standardCocharacter i ν
    standardCocharacter hG hi hν J
  let d : StandardCasselmanPresentation i ν J := standardCasselmanPresentationOfGeometry hG i hi ν hν standardCocharacter
    (genericMinimalParabolic k G hG T i hi ν hν) J hgeom.1 hgeom.2.1 hgeom.2.2.1 hgeom.2.2.2
  let hp := d.compatible.parabolic
  let hl := d.compatible.levi
  let ha := d.compatible.splitComponent
  have := ha.isAffine
  let := splitComponentPointTopology ha
  let e := Subgroup.centerCongr (MulEquiv.subgroupCongr d.levi_points_eq)
  let ψ := χ.comp e.toMonoidHom
  have hψ : IsCentralExponent ((RepresentedParabolic.jacquetFunctor d.p d.l d.r hp d.radical
      hl d.multiplication).obj π).representation ψ :=
    (isCentralExponent_normalizedJacquet_congr
      (isClosed_pointImage_comp d.p d.r hp.isClosedSubgroup d.radical.1.isClosedSubgroup)
      (pointImage_le_normalizer d.p d.l d.r d.radical) hU (levi_le_normalizer i ν J)
      π d.radical_points_eq d.levi_points_eq χ).mpr hχ
  let f := splitComponentCenterPointsMap d.p d.l ha
  let ξ := ψ.comp f
  have hξ : RepresentedParabolic.IsNormalizedJacquetExponent d.p d.l d.r hp hl d.radical
      d.multiplication ha π ξ :=
    isNormalizedJacquetExponent_of_isCentralExponent d.p d.l d.r hp hl d.radical
      d.multiplication ha π ψ hψ
  have hc := (ht.2 d.P d.M d.A d.p d.l d.a hp hl ha).2 d.rootPresentation d.U d.r
    d.radical d.multiplication ξ hξ
  let m := d.rootPresentation.standardCocharacterLift hstd
  have hm : cocharacterMapInt d.f m = x :=
    d.rootPresentation.cocharacterMapInt_standardCocharacterLift hstd
  have hpair := (d.rootPresentation.mem_nonnegCone_iff_standardPairing hG _).mp hc m
    (show IsStandardCocharacter i ν (rootSet i ν J) (cocharacterMapInt d.f m) by rw [hm]; exact hstd)
  let b := CocharacterUniformizer.latticeSection k d.A (Multiplicative.ofAdd m)
  have hb : e (f b) = z := by
    apply Subtype.ext
    apply Subtype.ext
    change (RepresentedParabolic.splitComponentPointsMap (d.l ≫ d.p) d.a (CocharacterUniformizer.cocharacterPoints
      k d.A m (SplitTorusValuation.uniformizerUnit k)) : rationalPoints G) = _
    rw [hz, uniformizerPowers_eq_cocharPoint, splitComponentPointsMap_cocharacterPoints,
      ← d.compatible.factor_comp, ← hm]
    rfl
  change ‖(χ z : ℂ)‖ ≤ 1
  rw [← hb]
  change ‖(ξ b : ℂ)‖ ≤ 1
  let hA := ha.isCentralSplitTorus.1.1
  have hval : (Plancherel.SplitTorus.valuation hA b).toAdd = (1 : ℝ) ⊗ₜ[ℤ] m :=
    Plancherel.SplitTorus.valuation_latticeSection hA m
  rw [Plancherel.SplitTorus.norm_eq_rpow_normalizedRealPart hA ξ hξ.1, hval]
  have hq : (1 : ℝ) < (LocalField.residueCardinality k : ℝ) := by
    exact_mod_cast LocalField.residueCardinality_gt_one k
  rw [latticePair_apply] at hpair
  exact (Real.rpow_le_rpow_of_exponent_le hq.le (neg_nonpos.mpr hpair)).trans_eq (Real.rpow_zero _)

end Langlands.Aubert.General.RationalPointFamily
