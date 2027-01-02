import Langlands.Endoscopy.Weighted.FacetCoverGenerators
import Langlands.Endoscopy.Weighted.FacetChartCoroots
import Langlands.Endoscopy.Weighted.FacetRootLiftScaling
import Langlands.Endoscopy.Weighted.PairRootTransport
import Langlands.Endoscopy.Weighted.OrdinaryDerivedPointMap
import Langlands.Endoscopy.Weighted.KostantBinaryAction
import Langlands.GroupScheme.Reductive.LinkedRootSpecialLinearHom
import Langlands.Geometry.Building.Kottwitz.SplitValuation
import Langlands.GroupScheme.AlgebraicFundamentalGroupCorootTransport
import Langlands.GroupScheme.IntegralModel.SimplyConnectedCoverModelReduction
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Langlands.GroupScheme.Reductive.IsogenyRootParametrization
import Langlands.GroupScheme.Rational.MergedRootGaloisData
import Langlands.GroupScheme.Rational.RootFactorPairGaloisTransport
import Langlands.GroupScheme.CentralIsogeny.TorusRestriction
import Langlands.Covering.BrylinskiDeligne.TorusK2BisectorChange

/-! # Generators on the simply connected cover in chart coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard GeometricLie
open GroupScheme.LocalSplitCell GroupScheme.LinkedRootParametrization
open GroupScheme.GaloisPointComparison Geometry.Building.SplitIntegralPinning
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 14000

namespace CoverConstruction

attribute [local instance] Facet.affineBaseChange RationalPinned.gaAffine

section Split
variable {k : Type u} [Field k] {G H J : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [IsAffineHom J.X.hom] {p : SplitPinning G}
  {d : H ⟶ G} {π : J ⟶ H} {h : IsSimplyConnectedDerivedCover d π}
  (q : p.DerivedCoverPinning d π h)

abbrev Pair (p : SplitPinning G) (j : p.rootIndex) :=
  LinkedRootParametrization p.inclusion (p.rootDatum.root j) (p.rootDatum.coroot j)

private abbrev tmap : q.pinning.torus ⟶ p.torus :=
  q.torusIso.hom ≫ (p.derivedCoverChoice d π h).scToTorus

open private SplitPinning.DerivedCoverPinning.inclusion_comp from
  Langlands.GroupScheme.SimplyConnected.DerivedCoverRootEquivarianceProof

private theorem square : q.pinning.inclusion ≫ π ≫ d = CommGroupScheme.groupHom (tmap q) ≫ p.inclusion :=
  SplitPinning.DerivedCoverPinning.inclusion_comp q

private theorem cochar_inj : Function.Injective (RealTorusSpace.cocharacterMapInt (tmap q)) := by
  have : IsFinite π.hom.hom.left := h.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion d.hom.hom.left := h.isDerivedSubgroup.1
  have : IsFinite (π ≫ d).hom.hom.left := by
    change IsFinite (π.hom.hom.left ≫ d.hom.hom.left)
    infer_instance
  have := isFinite_torusRestriction q.pinning.isMaximalTorus.2.1 p.isMaximalTorus.2.1
    (π ≫ d) (tmap q) (square q)
  exact cocharacterMapInt_injective_of_isFinite _

private theorem preimage {z : rationalPoints J}
    (hz : rationalPoints.map (π ≫ d) z ∈ (rationalPoints.map p.inclusion).range) :
    z ∈ (rationalPoints.map q.pinning.inclusion).range := by
  have hz' : z ∈ (SubgroupFunctor.range (subgroupIntersectionFst (π ≫ d) p.inclusion)).carrier
      (Over.mk (𝟙 (Spec (CommRingCat.of k)))) := by
    rw [range_subgroupIntersectionFst_eq_comap, SubgroupFunctor.mem_comap]
    exact hz
  obtain ⟨s, hs⟩ := SubgroupFunctor.mem_range.mp hz'
  refine ⟨s ≫ (CommGroupScheme.groupHom q.torusIso.inv).hom.hom, ?_⟩
  rw [rationalPoints.map_apply, ← q.inclusion_eq, Grp.comp_hom_hom, Category.assoc,
    ← Category.assoc _ _ (p.derivedCoverChoice d π h).scInclusion.hom.hom, ← Grp.comp_hom_hom]
  change s ≫ (CommGroupScheme.groupHom (q.torusIso.inv ≫ q.torusIso.hom)).hom.hom ≫ _ = _
  rw [Iso.inv_hom_id, show CommGroupScheme.groupHom (𝟙 _) = 𝟙 _ from rfl, Grp.id_hom_hom]
  erw [Category.id_comp]
  exact hs

private theorem closed {x : Ga k ⟶ G} (p : SplitPinning G) (hx : Mono x.hom.hom) :
    IsClosedSubgroup x := by
  have hV : RelativeRoot.IsVectorGroupOfDimension (Ga k) 1 :=
    ⟨VectorGroup.coordinates (CommRingCat.of k) 1, VectorGroup.isNaturalVectorCoordinates⟩
  have : Smooth (Ga k).X.hom := hV.smooth
  have : ConnectedSpace (Ga k).X.left := hV.connectedSpace
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  exact HomImage.isClosedSubgroup_of_mono x

include q in
private theorem image_represents {j : p.rootIndex} {x : Ga k ⟶ J}
    (hx : Mono x.hom.hom)
    (he : VectorGroup.IsTorusEquivariant p.inclusion (x ≫ π ≫ d) (p.rootDatum.root j)) :
    (RelativeRoot.subgroup p.inclusion (p.rootDatum.root j)).IsRepresentedBy (x ≫ π ≫ d) := by
  have : IsAffineHom p.torus.toGrp.X.hom := p.isMaximalTorus.2.1.isAffineHom
  have : Smooth G.X.hom := p.isConnectedReductive.smooth
  have : IsClosedImmersion x.hom.hom.left := closed q.pinning hx
  have : IsFinite π.hom.hom.left := h.isSimplyConnectedCover.isCentralIsogeny.isFinite
  have : IsClosedImmersion d.hom.hom.left := h.isDerivedSubgroup.1
  have : IsFinite (x ≫ π ≫ d).hom.hom.left := by
    change IsFinite (x.hom.hom.left ≫ π.hom.hom.left ≫ d.hom.hom.left)
    infer_instance
  have hr : p.rootDatum.root j ∈ roots p.inclusion := p.isRootDatum.2.1 ▸ Set.mem_range_self j
  have : Mono (x ≫ π ≫ d).hom.hom :=
    HomImage.mono_of_noHigherRoots p.isSplitTorus p.inclusion
      (VectorGroup.weightAction (p.rootDatum.root j)) (VectorGroup.coordinates (CommRingCat.of k) 1)
      (VectorGroup.isWeightVectorCoordinates_weightAction _) (x ≫ π ≫ d)
      (fun Z z v => he.weightAction_comp Z z v) hr.1 (p.hasNoHigherRoots _)
  exact he.represents_root p.isConnectedReductive p.isSplitTorus p.isMaximalTorus hr
    (p.hasNoHigherRoots _)

private def project {j : q.pinning.rootIndex} (X : Pair q.pinning j) : Pair p (q.indexEquiv j) := by
  have hx := SplitPinning.derivedCoverRootEquivariance k G H J p d π h q j X.positive
    X.positive_equivariant
  let l := q.pinning.rootDatum.reflectionPerm j j
  have hl : q.pinning.rootDatum.root l = -q.pinning.rootDatum.root j := by
    unfold l
    rw [ RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have hl' : p.rootDatum.root (q.indexEquiv l) = -p.rootDatum.root (q.indexEquiv j) := by
    have hi := (RootPointMap.projection q).reflection j j
    change q.indexEquiv l = p.rootDatum.reflectionPerm (q.indexEquiv j) (q.indexEquiv j) at hi
    rw [hi, RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have hy := SplitPinning.derivedCoverRootEquivariance k G H J p d π h q l X.negative
    (by rw [hl]; exact X.negative_equivariant)
  refine ⟨X.positive ≫ π ≫ d, X.negative ≫ π ≫ d,
    image_represents q X.positive_represents.1 hx, ?_, hx, hl' ▸ hy, ?_⟩
  · rw [← hl']
    exact image_represents q X.negative_represents.1 hy
  · intro Z a b a' b' z hz ha hb
    have hh := congrArg (fun v : Z ⟶ J.X => v ≫ (π ≫ d).hom.hom)
      (X.relation Z a b a' b' z hz ha hb)
    dsimp only [RootCell.RelationAt] at hh ⊢
    have ht : CommGroupScheme.groupHom (q.pinning.rootDatum.coroot j) ≫ q.pinning.inclusion ≫ π ≫ d =
        CommGroupScheme.groupHom (p.rootDatum.coroot (q.indexEquiv j)) ≫ p.inclusion := by
      rw [square, ← Category.assoc, ← q.coroot_eq j]
      rfl
    have ht' := congrArg (fun f => f.hom.hom) ht
    simp only [Grp.comp_hom_hom] at ht'
    simp only [MonObj.mul_comp, Grp.comp_hom_hom, Category.assoc, ht'] at hh ⊢
    exact hh

open private PinnedOrbit.exists_smul_of_line from Langlands.Endoscopy.Weighted.FacetHyperspecialRoots

private theorem normalized (j : q.pinning.rootIndex) (v : Additive (lieKernel G k))
    (hv : v ∈ weightSpace p.inclusion (p.rootDatum.root (q.indexEquiv j))) (hv0 : v ≠ 0) :
    ∃ X : Pair q.pinning j, Lie.targetMapLinear (project q X).positive k (gaEpsilon k) = v := by
  let X := q.pinning.linkedRootParametrization j
  let Y := project q X
  have : Mono Y.positive.hom.hom := Y.positive_represents.1
  have hn : Lie.targetMapLinear Y.positive k (gaEpsilon k) ≠ 0 := by
    intro he
    apply IntegralModel.gaEpsilon_ne_zero (R := k) k
    apply Lie.targetMapLinear_injective Y.positive k
    rw [he, map_zero]
  obtain ⟨s, hs⟩ := PinnedOrbit.exists_smul_of_line (PinnedOrbit.finrank_rootSpace (p := p) _)
    (LinkedRoots.tangent_mem Y.positive_equivariant) hn hv
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hv0 (hs.trans (zero_smul _ _))
  let x : q.pinning.RootParametrization j :=
    ⟨X.positive, X.positive_represents, closed q.pinning X.positive_represents.1, X.positive_equivariant⟩
  obtain ⟨Z,hZ⟩ := SplitPinning.RootParametrization.exists_linked _ (x.scale (Units.mk0 s hs0))
  refine ⟨Z, ?_⟩
  change Lie.targetMapLinear (Z.positive ≫ π ≫ d) k (gaEpsilon k) = v
  rw [hZ]
  change Lie.targetMapLinear ((scaleHom s ≫ X.positive) ≫ π ≫ d) k (gaEpsilon k) = v
  rw [Category.assoc]
  exact (targetMap_scaleHom_comp_gaEpsilon Y.positive s).trans hs.symm

end Split

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B} (C : Chart R P)

local notation "K" => SeparableClosure F
local notation "BC" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

section Lattice
open Geometry.Building.Kottwitz Covering.BrylinskiDeligne.TorusK2Cover
variable {H' J' : GroupScheme (Spec (CommRingCat.of (SeparableClosure F)))} [IsAffineHom J'.X.hom]
  {d' : H' ⟶ (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj C.G} {π' : J' ⟶ H'} {h' : IsSimplyConnectedDerivedCover d' π'}
  (q : C.p.toSplitPinning.DerivedCoverPinning d' π' h')

private def coords : cocharacterLattice q.pinning.torus →ₗ[ℤ] (D.X →ₗ[ℤ] ℤ) :=
  ((cocharacterDualEquiv C.p.toSplitPinning.torus C.p.isSplitTorus).trans C.L.weight.dualMap).toLinearMap.comp
    (RealTorusSpace.cocharacterMapInt (tmap q))

private theorem coords_coroot (j : q.pinning.rootIndex) :
    coords C q (q.pinning.rootDatum.coroot j) = D.datum.coroot' (C.L.index (q.indexEquiv j)) := by
  apply LinearMap.ext
  intro χ
  change latticePairing C.p.toSplitPinning.torus (C.L.weight χ) (q.pinning.rootDatum.coroot j ≫ tmap q) = _
  rw [q.coroot_eq j, ← C.p.toSplitPinning.isRootDatum.1]
  exact C.L.pairing _ χ

private theorem coords_range : LinearMap.range (coords C q) = Chart.corootModule R := by
  have ht := splitSimplyConnectedCorootSpan K J' h'.isSimplyConnectedCover.isSimplyConnected
    q.pinning.torus q.pinning.isSplitTorus q.pinning.inclusion q.pinning.isMaximalTorus
    _ q.pinning.rootDatum q.pinning.isRootDatum q.pinning.isReduced
  rw [← Submodule.map_top, ← ht]
  change Submodule.map _ (Submodule.span ℤ (Set.range q.pinning.rootDatum.coroot)) = _
  rw [Submodule.map_span]
  apply congrArg (Submodule.span ℤ)
  ext z
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
    exact ⟨_, (C.L.index (q.indexEquiv j)).property, (coords_coroot C q j).symm⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨j, hj⟩ := (q.indexEquiv.trans C.L.index).surjective ⟨a, ha⟩
    exact ⟨_, Set.mem_range_self j, (coords_coroot C q j).trans
      (congrArg (fun b : R => D.datum.coroot' b) hj)⟩

private def lattice : cocharacterLattice q.pinning.torus ≃ₗ[ℤ] Chart.corootModule R :=
  (LinearEquiv.ofInjective (coords C q)
    (((cocharacterDualEquiv C.p.toSplitPinning.torus C.p.isSplitTorus).trans C.L.weight.dualMap).injective.comp
      (cochar_inj q))).trans (LinearEquiv.ofEq _ _ (coords_range C q))

private abbrev idx (a : R) := q.indexEquiv.symm (C.L.index.symm a)

private theorem tuple {I₀ : Type i} [Finite I₀] (β : Module.Basis I₀ ℤ (Chart.corootModule R)) :
    ∃ e : rationalPoints q.pinning.torus.toGrp ≃* (I₀ → Kˣ), ∀ (a : R) (v : Kˣ),
      cocharacterPoint q.pinning.inclusion (q.pinning.rootDatum.coroot (idx C q a)) v =
        rationalPoints.map q.pinning.inclusion (e.symm (Chart.corootParameter β a v)) := by
  classical
  let := Fintype.ofFinite I₀
  let b := β.map (lattice C q).symm
  refine ⟨pointCoordinates q.pinning.isSplitTorus b, fun a v => ?_⟩
  let ν := q.pinning.rootDatum.coroot (idx C q a)
  have hc : lattice C q ν = ⟨D.datum.coroot' a,
      Submodule.subset_span ⟨a.val, a.property, rfl⟩⟩ := by
    apply Subtype.ext
    change coords C q ν = _
    rw [coords_coroot, idx, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have he : pointCoordinates q.pinning.isSplitTorus b (TorusSymbol.cocharacterPoint ν v) =
      Chart.corootParameter β a v := by
    funext i
    rw [pointCoordinates_cocharacterPoint]
    change v ^ (β.repr (lattice C q ν) i) = _
    rw [hc]
    rfl
  rw [← he, MulEquiv.symm_apply_apply]
  rfl

end Lattice

section Words
variable {E : Type u} [Field E] {G : GroupScheme (Spec (CommRingCat.of E))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {j : p.rootIndex} (X : Pair p j)

def word : rationalPoints G := X.xmPoint (-1) * X.xpPoint 1 * X.xmPoint (-1)

private theorem word_sq : word X * word X = cocharacterPoint p.inclusion (p.rootDatum.coroot j) (-1) := by
  have he := X.pinnedData.w_one_mul_self
  simp only [Langlands.Algebra.RankOneRelation.Data.w, inv_one] at he
  exact he

open GroupScheme.SpecialLinear.BinaryPresentation in
private theorem word_eq : word X = X.xpPoint 1 * X.xmPoint (-1) * X.xpPoint 1 := by
  have h : lower (-1 : E) * upper 1 * lower (-1) = upper 1 * lower (-1) * upper 1 := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.transvection_coe, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.single_apply, Matrix.one_apply]
  have he := congrArg (X.specialLinearHom (rootIndex_pairing_two p j)) h
  simp only [map_mul, specialLinearHom_upper, specialLinearHom_lower] at he
  exact he

end Words

open Langlands.AlgebraicGeometry.PointTopology

def chartEquiv : rationalPoints ((BC).obj C.G) ≃* GeometricLie.Points K C.G :=
  (TransferFactor.basePoints F K C.G).trans (MulAut.conj C.g)

theorem chartEquiv_torus (s : rationalPoints C.p.toSplitPinning.torus.toGrp) :
    chartEquiv C (rationalPoints.map C.p.toSplitPinning.inclusion s) =
      C.point ((ringTestSelfIso K).hom ≫ s) := by
  rw [chartEquiv, MulEquiv.trans_apply, MulAut.conj_apply, rationalPoints.map_apply, C.basePoints_torus]
  rfl

theorem chartEquiv_line (f : Ga K ⟶ (BC).obj C.G) (v : K) :
    chartEquiv C (fieldRootPoint f v) =
      C.g * Lie.affineBaseChangeEquiv F K C.G K (simpleRootPoint f v) * C.g⁻¹ := by
  rw [chartEquiv, MulEquiv.trans_apply, MulAut.conj_apply]
  change C.g * Lie.affineBaseChangeEquiv F K C.G K
    (AffineWeil.sectionsCoeffEquiv K _ (fieldRootPoint f v)) * C.g⁻¹ = _
  rw [KostantRootMaps.fieldRootPoint_coeff, simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint]
  rfl

theorem chartEquiv_coroot (a : R) (v : Kˣ) :
    ∃ t, chartEquiv C (cocharacterPoint C.p.toSplitPinning.inclusion
        (C.p.toSplitPinning.rootDatum.coroot (C.L.index.symm a)) v) = C.point t ∧
      ∀ χ : D.X, Lie.characterValue (C.L.weight χ) t = v ^ D.datum.coroot' a χ := by
  rw [C.p.toSplitPinning.cocharacterPoint_eq_map, chartEquiv_torus]
  refine ⟨_, rfl, fun χ => ?_⟩
  change Lie.characterValue (C.L.weight χ) ((ringTestSelfIso K).hom ≫
    ((Gm.pointsEquiv _ (Over.mk (𝟙 (Spec (CommRingCat.of K))))).symm
      (Units.map (secMap K).toMonoidHom v) ≫ (CommGroupScheme.groupHom
        (C.p.toSplitPinning.rootDatum.coroot (C.L.index.symm a))).hom.hom)) = _
  have hid : (ringTestSelfIso K).hom.left = 𝟙 (Spec (CommRingCat.of K)) := rfl
  rw [← Category.assoc, ← RootCell.symm_pointsEquiv_comp, hid, Scheme.Hom.id_appTop]
  exact (characterValue_affineUnit (C.L.weight χ) _ v).trans (by
    rw [← C.p.toSplitPinning.isRootDatum.1, C.L.pairing, Equiv.apply_symm_apply]
    rfl)

abbrev Lines (a : R) := Pair C.p.toSplitPinning (C.L.index.symm a)

theorem isLift {a : R} (Y : Lines C a)
    (hY : Lie.targetMapLinear Y.positive K (gaEpsilon K) = C.raw a) :
    C.IsRootLift a 1 (chartEquiv C (word Y)) := by
  refine ⟨Y.positive, Y.negative, Y.positive_equivariant, Y.negative_equivariant,
    Y.relation, by simpa using hY, ?_⟩
  rw [word_eq, map_mul, map_mul]
  change chartEquiv C (fieldRootPoint Y.positive 1) * chartEquiv C (fieldRootPoint Y.negative (-1)) *
    chartEquiv C (fieldRootPoint Y.positive 1) = _
  rw [chartEquiv_line, chartEquiv_line, map_mul, map_mul]
  group

section Lifts
variable {H' J' : GroupScheme (Spec (CommRingCat.of (SeparableClosure F)))} [IsAffineHom J'.X.hom]
  {d' : H' ⟶ (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).obj C.G}
  {π' : J' ⟶ H'} {h' : IsSimplyConnectedDerivedCover d' π'}
  (q : C.p.toSplitPinning.DerivedCoverPinning d' π' h')

private theorem getLines (a : R) :
    ∃ (X : Pair q.pinning (idx C q a)) (Y : Lines C a),
      Lie.targetMapLinear Y.positive K (gaEpsilon K) = C.raw a ∧
      (∀ s, rationalPoints.map (π' ≫ d') (X.xpPoint s) = Y.xpPoint s) ∧
      (∀ s, rationalPoints.map (π' ≫ d') (X.xmPoint s) = Y.xmPoint s) := by
  have hj : q.indexEquiv (idx C q a) = C.L.index.symm a := Equiv.apply_symm_apply _ _
  have hv : C.raw a ∈ weightSpace C.p.toSplitPinning.inclusion
      (C.p.toSplitPinning.rootDatum.root (q.indexEquiv (idx C q a))) := by
    rw [hj, ← C.L.root, Equiv.apply_symm_apply]
    exact C.mem a
  obtain ⟨X, hX⟩ := normalized q _ _ hv (C.nonzero a)
  refine ⟨X, ?_⟩
  have he : ∃ Y : Pair C.p.toSplitPinning (q.indexEquiv (idx C q a)),
      Lie.targetMapLinear Y.positive K (gaEpsilon K) = C.raw a ∧
      (∀ s, rationalPoints.map (π' ≫ d') (X.xpPoint s) = Y.xpPoint s) ∧
      (∀ s, rationalPoints.map (π' ≫ d') (X.xmPoint s) = Y.xmPoint s) := by
    refine ⟨project q X, hX, fun s => ?_, fun s => ?_⟩ <;>
      rw [rationalPoints.map_apply] <;> simp only [xpPoint, xmPoint] <;> rw [Category.assoc] <;> rfl
  rw [hj] at he
  exact he

private theorem map_coroot (a : R) (v : Kˣ) :
    rationalPoints.map (π' ≫ d') (cocharacterPoint q.pinning.inclusion
        (q.pinning.rootDatum.coroot (idx C q a)) v) =
      cocharacterPoint C.p.toSplitPinning.inclusion
        (C.p.toSplitPinning.rootDatum.coroot (C.L.index.symm a)) v := by
  have e : rationalPoints.map (π' ≫ d') (cocharacterPoint q.pinning.inclusion
        (q.pinning.rootDatum.coroot (idx C q a)) v) =
      cocharacterPoint C.p.toSplitPinning.inclusion
        (C.p.toSplitPinning.rootDatum.coroot (q.indexEquiv (idx C q a))) v :=
    (RootPointMap.projection q).coroot _ _
  rwa [idx, Equiv.apply_symm_apply] at e

end Lifts

open GroupScheme.SpecialLinear.BinaryPresentation

variable {H J : GroupScheme (Spec (CommRingCat.of F))}
  {I₀ : Type i} [Finite I₀]

/-- The projection on geometric points. -/
abbrev onPoints {G J : GroupScheme (Spec (CommRingCat.of F))} (f : J ⟶ G) :
    GeometricLie.Points K J →* GeometricLie.Points K G :=
  affinePointsTarget J f (CommAlgCat.of F K)

/-- The lower-upper-lower representative used on the simply connected group. -/
def rotation (E : Type u) [Field E] : Matrix.SpecialLinearGroup (Fin 2) E :=
  lower (-1) * upper 1 * lower (-1)

/-- Rank-one maps on the cover with specified projections onto normalized pairs in the chart. -/
structure System (f : J ⟶ C.G) (β : Module.Basis I₀ ℤ (Chart.corootModule R)) where
  tor : (I₀ → Kˣ) →* GeometricLie.Points K J
  inj : Function.Injective tor
  pre (z : GeometricLie.Points K J) (s : rationalPoints C.p.toSplitPinning.torus.toGrp) :
    onPoints f z = chartEquiv C (rationalPoints.map C.p.toSplitPinning.inclusion s) →
      ∃ t, z = tor t
  line : ∀ a : R, Lines C a
  tangent (a : R) : Lie.targetMapLinear (line a).positive K (gaEpsilon K) = C.raw a
  rep : R → Matrix.SpecialLinearGroup (Fin 2) K →* GeometricLie.Points K J
  pos (a : R) (s : K) : onPoints f (rep a (upper s)) = chartEquiv C ((line a).xpPoint s)
  neg (a : R) (s : K) : onPoints f (rep a (lower s)) = chartEquiv C ((line a).xmPoint s)
  cor (a : R) (v : Kˣ) : onPoints f (rep a (diag v)) = chartEquiv C
    (cocharacterPoint C.p.toSplitPinning.inclusion
      (C.p.toSplitPinning.rootDatum.coroot (C.L.index.symm a)) v)
  coord (a : R) (v : Kˣ) : rep a (diag v) = tor (Chart.corootParameter β a v)
  square (a : R) : rep a (rotation K) * rep a (rotation K) = rep a (diag (-1))

private theorem system_of_comparison (f : J ⟶ C.G) (β : Module.Basis I₀ ℤ (Chart.corootModule R))
    {H' J' : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom J'.X.hom]
    {d' : H' ⟶ (BC).obj C.G} {π' : J' ⟶ H'} {h' : IsSimplyConnectedDerivedCover d' π'}
    (q : C.p.toSplitPinning.DerivedCoverPinning d' π' h')
    (e : rationalPoints J' ≃* GeometricLie.Points K J)
    (he : ∀ z, onPoints f (e z) = chartEquiv C (rationalPoints.map (π' ≫ d') z)) :
    Nonempty (System C f β) := by
  obtain ⟨b, hb⟩ := tuple C q β
  choose X Y hY hpos hneg using getLines C q
  let incl := rationalPoints.map q.pinning.inclusion
  let φ (a : R) := (X a).specialLinearHom (rootIndex_pairing_two q.pinning (idx C q a))
  refine ⟨⟨e.toMonoidHom.comp (incl.comp b.symm.toMonoidHom), ?_, ?_, Y, hY,
    fun a => e.toMonoidHom.comp (φ a), ?_, ?_, ?_, ?_, ?_⟩⟩
  · have hm : Mono q.pinning.inclusion.hom.hom := q.pinning.isMaximalTorus.2.1.mono_overHom
    have hi : Function.Injective incl := fun _ _ h => (cancel_mono q.pinning.inclusion.hom.hom).mp h
    exact e.injective.comp (hi.comp b.symm.injective)
  · intro z s hz
    obtain ⟨z, rfl⟩ := e.surjective z
    rw [he] at hz
    obtain ⟨u, hu⟩ := preimage q (z := z) ⟨s, ((chartEquiv C).injective hz).symm⟩
    refine ⟨b u, ?_⟩
    change e z = e (incl (b.symm (b u)))
    rw [MulEquiv.symm_apply_apply, ← hu]
  · intro a s
    change onPoints f (e (φ a (upper s))) = _
    rw [he, show φ a (upper s) = (X a).xpPoint s from specialLinearHom_upper _ _ _, hpos]
  · intro a s
    change onPoints f (e (φ a (lower s))) = _
    rw [he, show φ a (lower s) = (X a).xmPoint s from specialLinearHom_lower _ _ _, hneg]
  · intro a v
    change onPoints f (e (φ a (diag v))) = _
    dsimp only [φ]
    rw [he, specialLinearHom_diag, map_coroot]
  · intro a v
    change e (φ a (diag v)) = e (incl (b.symm _))
    dsimp only [φ]
    rw [specialLinearHom_diag, hb]
  · intro a
    change e (φ a (rotation K)) * e (φ a (rotation K)) = e (φ a (diag (-1)))
    dsimp only [φ]
    rw [← map_mul]
    apply congrArg e
    simp only [rotation, map_mul, specialLinearHom_lower, specialLinearHom_upper, specialLinearHom_diag]
    exact word_sq (X a)

/-- Construct the rank-one maps by pulling the pinning back after correcting the chart conjugation. -/
theorem system (d : H ⟶ C.G) (π : J ⟶ H) (h : IsSimplyConnectedDerivedCover d π)
    (β : Module.Basis I₀ ℤ (Chart.corootModule R)) : Nonempty (System C (π ≫ d) β) := by
  let m := ((BC).obj C.G).innerIso ((TransferFactor.basePoints F K C.G).symm C.g⁻¹)
  let d' := (BC).map d ≫ m.hom
  let π' := (BC).map π
  have hK := h.fieldBaseChange K
  have h' : IsSimplyConnectedDerivedCover d' π' := ⟨hK.isConnectedReductive,
    hK.isDerivedSubgroup.comp_iso_via_comap m, hK.isSimplyConnectedCover⟩
  have : IsAffineHom ((BC).obj J).X.hom :=
    h'.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive.isAffineHom
  apply system_of_comparison C (π ≫ d) β (C.p.toSplitPinning.derivedCoverPinning d' π' h')
    (TransferFactor.basePoints F K J)
  intro z
  have hz := TransferFactor.basePoints_comp_baseChange_innerIso (π ≫ d) C.g⁻¹ z
  rw [Functor.map_comp, Category.assoc] at hz
  rw [chartEquiv, MulEquiv.trans_apply, MulAut.conj_apply, rationalPoints.map_apply]
  change _ = C.g * TransferFactor.basePoints F K C.G (z ≫ ((BC).map π ≫ (BC).map d ≫ m.hom).hom.hom) * C.g⁻¹
  rw [hz, inv_inv, ← mul_assoc C.g, mul_inv_cancel_left, mul_inv_cancel_right]

end CoverConstruction
end Langlands.Endoscopy.Weighted.Facet
