import Langlands.BaseChange.Unitary.RationalBorelModelSplitDirection
import Langlands.BaseChange.Unitary.RationalBorelModelTorusCoordinates
import Langlands.GroupScheme.Rational.DerivedCoverNormalizerLift
import Langlands.GroupScheme.Rational.PointContainmentFromDensity
import Langlands.GroupScheme.Rational.WeylTorusNorm
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt

/-! # The Weyl group of the adjoint Borel model -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.Group.RelativeWeyl Langlands.Plancherel Langlands.GroupScheme.CocharacterUniformizer
open Langlands.Geometry.Building
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair

universe u

variable {k : Type u} [Field k] [TopologicalSpace k] [ValuativeRel k]
  [IsNonarchimedeanLocalField k]
  {G : Type u} [Group G] [TopologicalSpace G] {B : BorelData G}
  {M : RationalBorelModel k B} {D : M.IntegralAdjointPair}
  {C : D.OppositeDirection}

private theorem cocharacterValuation_map {H : Type u} [Group H] [TopologicalSpace H]
    {Q : BorelData H} (N : RationalBorelModel k Q)
    {A : FieldCommGroup k} {a : A.toGrp ⟶ N.torus.toGrp} (ha : IsMaximalSplitTorus a)
    (σ : A ≅ A) (ρ : N.torus ≅ N.torus)
    (h : a ≫ CommGroupScheme.groupHom ρ.hom = CommGroupScheme.groupHom σ.hom ≫ a)
    (x : rationalPoints N.torus.toGrp) :
    N.cocharacterValuation ha (rationalPoints.map (CommGroupScheme.groupHom ρ.hom) x) =
      (cocharacterAut σ).toAddEquiv.toMultiplicative (N.cocharacterValuation ha x) := by
  let v := N.cocharacterValuation ha
  let c := v x
  let y := N.torusUniformizer a c
  let f := rationalPoints.map (CommGroupScheme.groupHom ρ.hom)
  have hv : v (x * y⁻¹) = 1 := by
    rw [map_mul, map_inv, N.cocharacterValuation_uniformizer ha, mul_inv_cancel]
  have hker : v.ker = rationalCommonNormKernel N.torus.toGrp :=
    (N.ker_cocharacterValuation ha).trans N.torusIntegralPoints_eq_normKernel
  have hz : f (x * y⁻¹) ∈ rationalCommonNormKernel N.torus.toGrp := by
    have hd : x * y⁻¹ ∈ rationalCommonNormKernel N.torus.toGrp := hker ▸ hv
    rw [mem_rationalCommonNormKernel_iff_valuation] at hd ⊢
    intro χ
    rw [← rationalCharacterValuation_characterRestrict]
    exact hd _
  have hv' : v (f x) = v (f y) := by
    rw [← hker, MonoidHom.mem_ker, map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one] at hz
    exact hz
  have hf : f y = N.torusUniformizer a ((cocharacterAut σ).toAddEquiv.toMultiplicative c) := by
    let p := (Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of k)))).symm
      (SplitTorusValuation.uniformizerUnit k)
    change f (rationalPoints.map a (rationalPoints.map (CommGroupScheme.groupHom c.toAdd) p)) =
      rationalPoints.map a (rationalPoints.map (CommGroupScheme.groupHom (c.toAdd ≫ σ.hom)) p)
    dsimp only [f]
    rw [← rationalPoints.map_comp_apply, h, rationalPoints.map_comp_apply]
    rw [← rationalPoints.map_comp_apply]
    rfl
  exact hv'.trans (hf ▸ N.cocharacterValuation_uniformizer ha _)

private abbrev torusEmbedding (D : M.IntegralAdjointPair) : D.genericTorus.toGrp ⟶ D.genericGroup :=
  D.genericTorusToBorel ≫ D.genericBorelMap

namespace OppositeDirection.SplitDirection

variable (s : C.SplitDirection)

private local instance : TopologicalSpace D.Points := D.pointTopology
private local instance : IsAffineHom D.genericGroup.X.hom := D.genericReductive.isAffineHom
private local instance : Mono s.ambient.hom.hom.left := s.maximalSplit.1.2.mono
private local instance : Mono D.torusEmbedding.hom.hom.left := D.genericBorelPair.2.2.1.mono

private theorem split_point_mem_borelTorus (x : rationalPoints s.split.toGrp) :
    rationalPoints.map s.ambient x ∈ (D.pointBorel C).borel.M := by
  exact ⟨rationalPoints.map s.splitToTorus x, (rationalPoints.map_comp_apply _ _ _).symm⟩

private theorem conjSplitRange_le_torusRange (n : D.Points)
    (hn : n ∈ normalizer (D.pointBorel C).borel.M) :
    SubgroupFunctor.range (s.ambient ≫ (D.genericGroup.innerIso n).hom) ≤
      SubgroupFunctor.range D.torusEmbedding := by
  let : Smooth s.split.X.hom := s.maximalSplit.1.1.smooth
  let : IsAffineHom s.split.X.hom := s.maximalSplit.1.1.isAffineHom
  let : ConnectedSpace s.split.X.left := s.maximalSplit.1.1.connectedSpace
  apply SubgroupFunctor.range_le_of_localField_points D.genericBorelPair.2.2.1
  rintro _ ⟨x, rfl⟩
  change x ≫ (s.ambient ≫ (D.genericGroup.innerIso n).hom).hom.hom ∈ (D.pointBorel C).borel.M
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
  exact ((Subgroup.mem_normalizer_iff.mp hn) _).mp (s.split_point_mem_borelTorus x)

private theorem torusRange_isNormalizedBy :
    (SubgroupFunctor.range D.torusEmbedding).IsNormalizedBy (torusNormalizer s.ambient) := by
  rw [← s.centralizer_eq]
  exact torusCentralizer_isNormalizedBy_torusNormalizer s.ambient

/-- Every rational normalizer of the split torus normalizes its centralizer,
the chosen maximal torus. -/
theorem mem_torusNormalizer_of_mem_splitNormalizer {n : D.Points}
    (hn : n ∈ normalizerPoints s.ambient) : n ∈ normalizerPoints D.torusEmbedding := by
  apply torusNormalizer_le_normalizerPoints
  intro V a x hx
  have hg := (torusNormalizer s.ambient).comp_mem a
    (normalizerPoints_le_torusNormalizer s.ambient hn)
  refine ⟨s.torusRange_isNormalizedBy V _ x hg hx, ?_⟩
  simpa only [inv_inv] using
    s.torusRange_isNormalizedBy V _ x (((torusNormalizer s.ambient).carrier V).inv_mem hg) hx

/-- The point normalizer of the Borel torus agrees with the rational points
of the normalizer of the maximal split torus. -/
theorem pointNormalizer_eq :
    normalizer (D.pointBorel C).borel.M = normalizerPoints s.ambient := by
  ext n
  constructor
  · intro hn
    apply s.maximalSplit.mem_normalizerPoints_of_commute_conjugate n
    intro V x y
    have hx := s.conjSplitRange_le_torusRange n hn V (show
      x ≫ (s.ambient ≫ (D.genericGroup.innerIso n).hom).hom.hom ∈
        (SubgroupFunctor.range (s.ambient ≫ (D.genericGroup.innerIso n).hom)).carrier V from
      ⟨x, rfl⟩)
    rw [← s.centralizer_eq, torusCentralizer_eq_centralizer_range] at hx
    exact SubgroupFunctor.commute_of_mem_centralizer hx ⟨y, rfl⟩
  · intro hn
    let m : normalizerPoints D.torusEmbedding := ⟨n, s.mem_torusNormalizer_of_mem_splitNormalizer hn⟩
    have hconj (m' : normalizerPoints D.torusEmbedding) (x : D.Points)
        (hx : x ∈ (D.pointBorel C).borel.M) :
        (m' : D.Points) * x * (m' : D.Points)⁻¹ ∈ (D.pointBorel C).borel.M := by
      exact SubgroupFunctor.conj_mem_of_mem_normalizer
        (normalizerPoints_le_torusNormalizer D.torusEmbedding m'.2) hx
    refine Subgroup.mem_normalizer_iff.mpr fun x => ⟨hconj m x, ?_⟩
    intro hx
    have h := hconj m⁻¹ (n * x * n⁻¹) hx
    convert h using 1
    change x = n⁻¹ * (n * x * n⁻¹) * (n⁻¹)⁻¹
    group

/-- The point centralizer of the Borel torus agrees with the rational points
of the centralizer of the maximal split torus. -/
theorem pointCentralizer_eq :
    Langlands.Group.RelativeWeyl.centralizer (D.pointBorel C).borel.M =
      centralizerPoints s.ambient := by
  ext n
  constructor
  · intro hn
    apply (mem_centralizerPoints s.ambient).mpr
    apply Grp.hom_ext
    let : Smooth s.split.X.hom := s.maximalSplit.1.1.smooth
    let : IsAffineHom s.split.X.hom := s.maximalSplit.1.1.isAffineHom
    let : ConnectedSpace s.split.X.left := s.maximalSplit.1.1.connectedSpace
    have : IsReduced s.split.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k
        s.split.X.left s.split.X.hom
    apply hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_localField k s.split.toGrp)
    intro x
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    have h := Set.mem_centralizer_iff.mp hn _ (s.split_point_mem_borelTorus x)
    change (x ≫ s.ambient.hom.hom) * n = n * (x ≫ s.ambient.hom.hom) at h
    rw [← h, mul_inv_cancel_right]
  · intro hn
    have h := centralizerPoints_le_torusCentralizer s.ambient hn
    rw [s.centralizer_eq] at h
    obtain ⟨y, rfl⟩ := h
    apply Set.mem_centralizer_iff.mpr
    rintro _ ⟨x, rfl⟩
    exact (show Commute x y from mul_comm x y).map (rationalPoints.map D.torusEmbedding)

/-- The Weyl quotient of the point Borel agrees with the algebraic relative
Weyl quotient of the maximal split torus. -/
def weylEquiv : (D.pointBorel C).W ≃* relativeWeylGroup s.ambient :=
  QuotientGroup.congr _ _ (MulEquiv.subgroupCongr s.pointNormalizer_eq) (by
    rw [Subgroup.map_equiv_eq_comap_symm]
    ext n
    exact Iff.of_eq (congrArg (fun H : Subgroup D.Points => n.val ∈ H)
      s.pointCentralizer_eq))

@[simp] theorem weylEquiv_mk (n : normalizer (D.pointBorel C).borel.M) :
    s.weylEquiv (QuotientGroup.mk n) =
      QuotientGroup.mk (⟨n.val, s.pointNormalizer_eq ▸ n.property⟩ : normalizerPoints s.ambient) :=
  rfl

/-- In cocharacter coordinates the point Weyl group acts by the integral
cocharacter action of the algebraic relative Weyl group. -/
def coordinateWeylAction {r : ℕ} (e : cocharacterLattice s.split ≃+ (Fin r → ℤ)) :
    (D.pointBorel C).W →* MulAut (Multiplicative (Fin r → ℤ)) where
  toFun w := (e.toMultiplicative.symm.trans
    (relativeWeylCocharacterAction s.ambient (s.weylEquiv w)).toAddEquiv.toMultiplicative).trans
      e.toMultiplicative
  map_one' := by
    apply MulEquiv.ext
    intro x
    simp only [map_one, MulEquiv.trans_apply]
    exact e.toMultiplicative.apply_symm_apply x
  map_mul' w w' := by
    apply MulEquiv.ext
    intro x
    simp only [map_mul, MulEquiv.trans_apply, MulAut.coe_mul, Function.comp_apply,
      MulEquiv.symm_apply_apply]
    rfl

theorem coordinateWeylAction_apply {r : ℕ} (e : cocharacterLattice s.split ≃+ (Fin r → ℤ))
    (w : (D.pointBorel C).W) (ν : cocharacterLattice s.split) :
    (s.coordinateWeylAction e w (Multiplicative.ofAdd (e ν))).toAdd =
      e (relativeWeylCocharacterAction s.ambient (s.weylEquiv w) ν) := by
  change e (relativeWeylCocharacterAction s.ambient (s.weylEquiv w)
    (e.toMultiplicative.symm (e.toMultiplicative (Multiplicative.ofAdd ν))).toAdd) = _
  rw [MulEquiv.symm_apply_apply]
  rfl

/-- The valuation of rational torus points is equivariant for the actual
point normalizer action and the split cocharacter action. -/
theorem valuation_equivariant {r : ℕ} (e : cocharacterLattice s.split ≃+ (Fin r → ℤ))
    (w : (D.pointBorel C).W) (t : (D.pointBorel C).borel.M) :
    ((D.rationalModel C).torusCoordinates s.maximalSplitInTorus e).valuation
      (torusAction (D.pointBorel C).borel.M w t) =
    s.coordinateWeylAction e w
      (((D.rationalModel C).torusCoordinates s.maximalSplitInTorus e).valuation t) := by
  let N := D.rationalModel C
  obtain ⟨n, rfl⟩ := QuotientGroup.mk_surjective w
  obtain ⟨x, rfl⟩ := N.torusPointEquiv.surjective t
  let n' : normalizerPoints s.ambient := ⟨n.val, s.pointNormalizer_eq ▸ n.property⟩
  let m : normalizerPoints D.torusEmbedding :=
    ⟨n.val, s.mem_torusNormalizer_of_mem_splitNormalizer n'.property⟩
  let σ := normalizingAut s.ambient n'
  let ρ := normalizingAut D.torusEmbedding m
  let f := rationalPoints.map (CommGroupScheme.groupHom ρ.hom)
  have ha : s.splitToTorus ≫ CommGroupScheme.groupHom ρ.hom =
      CommGroupScheme.groupHom σ.hom ≫ s.splitToTorus := by
    have hab := isNormalizingPoint_normalizingAut s.ambient n'
    have ht := isNormalizingPoint_normalizingAut D.torusEmbedding m
    change s.ambient ≫ (D.genericGroup.innerIso (n : D.Points)).hom =
      CommGroupScheme.groupHom σ.hom ≫ s.ambient at hab
    change D.torusEmbedding ≫ (D.genericGroup.innerIso (n : D.Points)).hom =
      CommGroupScheme.groupHom ρ.hom ≫ D.torusEmbedding at ht
    let : Mono D.torusEmbedding.hom.hom := D.genericBorelPair.2.2.1.mono_overHom
    apply Grp.hom_ext
    apply (cancel_mono D.torusEmbedding.hom.hom).mp
    have hh : (s.splitToTorus ≫ CommGroupScheme.groupHom ρ.hom) ≫ D.torusEmbedding =
        (CommGroupScheme.groupHom σ.hom ≫ s.splitToTorus) ≫ D.torusEmbedding := by
      simpa only [Category.assoc, ← ht] using hab
    simpa only [Grp.comp_hom_hom] using congrArg (fun q => q.hom.hom) hh
  have ht : torusAction (D.pointBorel C).borel.M (QuotientGroup.mk n) (N.torusPointEquiv x) =
      N.torusPointEquiv (f x) := by
    apply Subtype.ext
    rw [torusAction_mk_apply]
    change (n : D.Points) * (x ≫ D.torusEmbedding.hom.hom) * (n : D.Points)⁻¹ =
      (x ≫ (CommGroupScheme.groupHom ρ.hom).hom.hom) ≫ D.torusEmbedding.hom.hom
    simpa only [constantPoint_self] using (comp_normalizingAut_hom D.torusEmbedding x m).symm
  rw [ht]
  change e.toMultiplicative (N.cocharacterValuation s.maximalSplitInTorus
    (N.torusPointEquiv.symm (N.torusPointEquiv (f x)))) =
    s.coordinateWeylAction e (QuotientGroup.mk n) (e.toMultiplicative
      (N.cocharacterValuation s.maximalSplitInTorus (N.torusPointEquiv.symm (N.torusPointEquiv x))))
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]
  calc
    _ = e.toMultiplicative ((cocharacterAut σ).toAddEquiv.toMultiplicative
        (N.cocharacterValuation s.maximalSplitInTorus x)) :=
      congrArg e.toMultiplicative (cocharacterValuation_map N s.maximalSplitInTorus σ ρ ha x)
    _ = _ := by
      simp only [coordinateWeylAction, MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.trans_apply,
        MulEquiv.symm_apply_apply, weylEquiv_mk, relativeWeylCocharacterAction_mk]
      rfl

end OppositeDirection.SplitDirection

end Langlands.BaseChange.Unitary.PrincipalSeries.RationalBorelModel.IntegralAdjointPair
