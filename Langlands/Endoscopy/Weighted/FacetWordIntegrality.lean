import Langlands.Endoscopy.Weighted.FacetOrbitDepth
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyRootCoordinates
import Langlands.GroupScheme.SplitExistence.RankOnePoints
import Langlands.GroupScheme.Rational.NegativeRootPartner
import Langlands.GroupScheme.Rational.MaximalSplitGeneratedCell
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.Ngo.PrincipalRootBracketProof
import Langlands.Endoscopy.Weighted.ToralIntegralProof
import Langlands.GroupScheme.Rational.SteinbergGaloisDerivatives
import Langlands.GroupScheme.SplitExistence.OppositeFactorPairs
import Langlands.GroupScheme.Reductive.LocalWeylNormalizationField
import Langlands.Geometry.Building.FullValidity.DatumTransport.RootSystem
import Langlands.GroupScheme.SplitExistence.BasedChevalleyPinning
import Langlands.GroupScheme.Reductive.LocalSplitNegSimple

/-! # Integral matrices of the root vectors of a chart presented by words

For a split pinning `p` of a group `H` over a field `E` and any Chevalley model `M` built
from data on the based root datum of `p`, the positive and negative maps of Kostant root
maps with unit coefficients are identified with the root maps of `M` at `a` and, up to a
sign, at the reflected root `-a`. Hence the simple lifts `pos 1 · neg (-1) · pos 1` have
matrices with integer entries and integer inverse in the model, and so does every product
of them. The pinned root vectors have the integer matrices `e_a` of the model, so their
conjugates by such products have integer matrices as well. For a chart presented by words,
every root vector is such a conjugate, and its matrix entries have nonnegative valuation.
-/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj GeometricLie Classical

universe i x y r u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section RootMaps

open RelativeRoot RelativeRoot.WeightVectorUniqueness

variable {E : Type u} [Field E]

/-- A torus-equivariant endomorphism of a vector group with weight coordinates of a nonzero
weight of a split torus is scalar-linear in these coordinates. -/
theorem isCoordinateLinear_of_equivariant
    {T : CommGroupScheme (Spec (CommRingCat.of E))} {V : GroupScheme (Spec (CommRingCat.of E))}
    {n : ℕ} {e : ∀ X : Over (Spec (CommRingCat.of E)),
      (X ⟶ V.X) ≃* Multiplicative (Fin n → Γ(X.left, ⊤))}
    {b : AutomorphicAction T.toGrp V} {a : characterLattice T} {q : V ⟶ V}
    (hT : IsSplitTorus T.toGrp) (ha : a ≠ 0) (he : IsWeightVectorCoordinates b a e)
    (hq : ∀ (X : Over (Spec (CommRingCat.of E))) (s : X ⟶ T.X) (v : X ⟶ V.X),
      b.act s v ≫ q.hom.hom = b.act s (v ≫ q.hom.hom)) :
    IsCoordinateLinear e q := by
  intro X c v
  suffices h : coordinateSmul e X c v ≫ q.hom.hom = coordinateSmul e X c (v ≫ q.hom.hom) by
    rw [h, coordinateSmul_coord]
  obtain ⟨D, hD, ζ, hζ⟩ := hT.exists_pairing_eq_pos ha
  have huniv : ∀ u : universalScheme E n ⟶ V.X,
      coordinateSmul e _ (universalScalar E n) u ≫ q.hom.hom =
        coordinateSmul e _ (universalScalar E n) (u ≫ q.hom.hom) := by
    intro u
    apply he.1.cancel (powerMap D) (powerMap_appTop_injective hD)
    rw [← Category.assoc, he.powerMap_coordinateSmul hζ, hq, he.powerMap_coordinateSmul hζ,
      Category.assoc]
  obtain ⟨g, hg₁, hg₂⟩ : ∃ g : X ⟶ universalScheme E n,
      g.left.appTop (universalScalar E n) = c ∧ g ≫ universalPoint e = v :=
    ⟨_, classifyingMap_universalScalar X c _, classifyingMap_universalPoint he.1 X c v⟩
  rw [← hg₁, ← hg₂, ← he.1.comp_coordinateSmul, Category.assoc, huniv,
    he.1.comp_coordinateSmul, Category.assoc]

theorem gaEpsilon_eq_standardEpsilon :
    LocalSplitCell.gaEpsilon (R := E) (CommRingCat.of E) = VectorGroup.standardEpsilon E := by
  apply Additive.toMul.injective
  apply Subtype.ext
  rw [VectorGroup.standardEpsilon_val_eq_scalarPoint]
  rfl

local instance gaAffine : IsAffineHom (VectorGroup.groupScheme (CommRingCat.of E) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of E) 1

/-- The standard epsilon vector spans the Lie algebra of the additive line. -/
theorem exists_smul_standardEpsilon'
    (z : Additive (lieKernel (VectorGroup.groupScheme (CommRingCat.of E) 1) (CommRingCat.of E))) :
    ∃ c : E, c • VectorGroup.standardEpsilon E = z := by
  let L := RelativeRoot.vectorLieCoordinates (VectorGroup.coordinates (CommRingCat.of E) 1)
    VectorGroup.isNaturalVectorCoordinates (CommAlgCat.of E E)
  have he : L (VectorGroup.standardEpsilon E) = fun _ => 1 := by
    change L (L.symm (fun _ => 1)) = _
    exact L.apply_symm_apply _
  refine ⟨L z 0, L.injective ?_⟩
  rw [map_smul, he]
  funext j
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  exact congrArg (L z) (Subsingleton.elim 0 j)

variable {H : GroupScheme (Spec (CommRingCat.of E))} [IsAffineHom H.X.hom]
  {p : SplitPinning H}

/-- The torus law of an equivariant root line in terms of the weight action. -/
theorem weightAction_comp_of_isTorusEquivariant {α : characterLattice p.torus}
    {x : VectorGroup.groupScheme (CommRingCat.of E) 1 ⟶ H}
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x α)
    (T : Over (Spec (CommRingCat.of E))) (t : T ⟶ p.torus.X)
    (v : T ⟶ (VectorGroup.groupScheme (CommRingCat.of E) 1).X) :
    (VectorGroup.weightAction α).act t v ≫ x.hom.hom =
      (t ≫ p.inclusion.hom.hom) * (v ≫ x.hom.hom) * (t ≫ p.inclusion.hom.hom)⁻¹ := by
  have hw : (VectorGroup.weightAction α).act t v =
      VectorGroup.scalarPoint (CommRingCat.of E) T
        (VectorGroup.charValue α T t *
          (VectorGroup.coordinates (CommRingCat.of E) 1 T v).toAdd 0) := by
    apply VectorGroup.points_ext
    intro j
    rw [VectorGroup.coordinates_weightAction_act, VectorGroup.coordinates_scalarPoint]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Subsingleton.elim j 0]
  rw [hw, ← hx, VectorGroup.scalarPoint_coordinate]

/-- A map of an additive line into an equivariant representative of a root subgroup, with
the same weight, factors through a rescaling of the representative. -/
theorem exists_eq_scaleHom_comp_of_factor {α : characterLattice p.torus} (hα : α ≠ 0)
    {x w : VectorGroup.groupScheme (CommRingCat.of E) 1 ⟶ H}
    (hwr : (RelativeRoot.subgroup p.inclusion α).IsRepresentedBy w)
    (hw : VectorGroup.IsTorusEquivariant p.inclusion w α)
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x α) :
    ∃ l : E, x = LocalSplitCell.scaleHom l ≫ w := by
  have hrange := MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant p.inclusion α x hx
  let q := hwr.factorHom x hrange
  have hq : q ≫ w = x := hwr.factorHom_comp _ _
  have : Mono w.hom.hom := hwr.1
  have hc (T : Over (Spec (CommRingCat.of E)))
      (v : T ⟶ (VectorGroup.groupScheme (CommRingCat.of E) 1).X) :
      (v ≫ q.hom.hom) ≫ w.hom.hom = v ≫ x.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, hq]
  have hequiv : ∀ (T : Over (Spec (CommRingCat.of E))) (t : T ⟶ p.torus.X)
      (v : T ⟶ (VectorGroup.groupScheme (CommRingCat.of E) 1).X),
      (VectorGroup.weightAction α).act t v ≫ q.hom.hom =
        (VectorGroup.weightAction α).act t (v ≫ q.hom.hom) := by
    intro T t v
    apply (cancel_mono w.hom.hom).mp
    rw [hc, weightAction_comp_of_isTorusEquivariant hx,
      weightAction_comp_of_isTorusEquivariant hw, hc]
  have hlin := isCoordinateLinear_of_equivariant p.isSplitTorus hα
    (VectorGroup.isWeightVectorCoordinates_weightAction (n := 1) α) hequiv
  obtain ⟨l, hl⟩ := LocalSplitCell.exists_eq_scaleHom hlin
  exact ⟨l, by rw [← hq, hl]⟩

/-- The positive maps of Kostant root maps with unit coefficients are the root maps of any
Chevalley model of the pinning. -/
theorem KostantRootMaps.pos_eq_chevalley (m : KostantRootMaps p (fun _ => 1))
    {D : SplitExistence.ChevalleyData p.rootDatum p.base} (M : D.ChevGroup E)
    (a : p.base.support) : m.pos a = (p.chevalleyRootParametrization M a.val).hom := by
  let y := p.chevalleyNormalizedRootParametrization M a
  have hr := y.represents
  have hrange := MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant p.inclusion
    (p.rootDatum.root a) (m.pos a) (m.pos_weight a)
  let q := hr.factorHom (m.pos a) hrange
  have hq : q ≫ y.hom = m.pos a := hr.factorHom_comp _ _
  have : Mono y.hom.hom.hom := y.represents.1
  have hc (T : Over (Spec (CommRingCat.of E)))
      (w : T ⟶ (VectorGroup.groupScheme (CommRingCat.of E) 1).X) :
      (w ≫ q.hom.hom) ≫ y.hom.hom.hom = w ≫ (m.pos a).hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, hq]
  have hequiv : ∀ (T : Over (Spec (CommRingCat.of E))) (t : T ⟶ p.torus.X)
      (v : T ⟶ (VectorGroup.groupScheme (CommRingCat.of E) 1).X),
      (VectorGroup.weightAction (p.rootDatum.root a)).act t v ≫ q.hom.hom =
        (VectorGroup.weightAction (p.rootDatum.root a)).act t (v ≫ q.hom.hom) := by
    intro T t v
    apply (cancel_mono y.hom.hom.hom).mp
    rw [hc, weightAction_comp_of_isTorusEquivariant (m.pos_weight a),
      weightAction_comp_of_isTorusEquivariant y.torus_equivariant, hc]
  have hlin := isCoordinateLinear_of_equivariant p.isSplitTorus (p.rootDatum.ne_zero a)
    (VectorGroup.isWeightVectorCoordinates_weightAction (n := 1) (p.rootDatum.root a)) hequiv
  have he : Lie.targetMapLinear q (CommRingCat.of E) (VectorGroup.standardEpsilon E) =
      VectorGroup.standardEpsilon E := by
    apply Lie.targetMapLinear_injective y.hom (CommRingCat.of E)
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, hq, y.derivative,
      ← gaEpsilon_eq_standardEpsilon, ← m.tangent a, Int.cast_one, one_smul]
  have hid : q = 𝟙 _ :=
    RelativeRoot.eq_id_of_coordinateLinear_of_targetMapLinear_eq_self
      VectorGroup.isNaturalVectorCoordinates hlin (fun z => by
        obtain ⟨c, rfl⟩ := exists_smul_standardEpsilon' z
        rw [map_smul, he])
  rw [← hq, hid, Category.id_comp]
  rfl

omit [IsAffineHom H.X.hom] in
/-- Rescaling a representative of a subgroup functor by a nonzero scalar gives a
representative. -/
theorem isRepresentedBy_scaleHom_comp {F : SubgroupFunctor H}
    {v : VectorGroup.groupScheme (CommRingCat.of E) 1 ⟶ H} (hv : F.IsRepresentedBy v)
    {l : E} (hl : l ≠ 0) : F.IsRepresentedBy (LocalSplitCell.scaleHom l ≫ v) := by
  let e := LocalSplitCell.scaleIso (Units.mk0 l hl)
  change F.IsRepresentedBy (e.hom ≫ v)
  refine ⟨?_, by rw [SubgroupFunctor.range_iso_comp]; exact hv.2⟩
  have : Mono v.hom.hom := hv.1
  have : IsIso e.hom.hom.hom := (inferInstance : IsIso ((Grp.forget _).mapIso e).hom)
  change Mono (e.hom.hom.hom ≫ v.hom.hom)
  infer_instance

open scoped MonoidalCategory

local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of E)))

/-- Field elements are faithfully carried to scalars on the base point. -/
theorem baseScalar_pt_injective :
    Function.Injective (LocalSplitCell.baseScalar (R := E) pt) := by
  have : Nontrivial Γ((pt).left, ⊤) := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have h' := congrArg (Scheme.ΓSpecIso (CommRingCat.of E)).hom.hom h
    simp only [map_zero, map_one] at h'
    exact zero_ne_one h'
  exact (LocalSplitCell.baseScalar pt).injective

/-- If the rank-one relation holds for `u` and a rescaling `l • v`, then `l ≠ 0`: for `l = 0`
the relation puts a torus point into a root subgroup, which forces `1 + y = 1`. -/
theorem ne_zero_of_relationOver {α : characterLattice p.torus} (hα : α ≠ 0)
    {χv : cocharacterLattice p.torus} {u v : VectorGroup.groupScheme (CommRingCat.of E) 1 ⟶ H}
    (hur : (RelativeRoot.subgroup p.inclusion α).IsRepresentedBy u) {l : E}
    (hrel : RootCell.RelationOver p.inclusion χv u (LocalSplitCell.scaleHom l ≫ v) pt)
    {y : E} (hy : y ≠ 0) (hy1 : 1 + y ≠ 0) : l ≠ 0 := by
  rintro rfl
  let jE := LocalSplitCell.baseScalar (R := E) pt
  have hfb : ∀ z : Γ((pt).left, ⊤), z = 0 ∨ IsUnit z :=
    fun z => RankOneRootCellRelation.field_base (k := E) z
  have hne : (1 + 1 * jE y : Γ((pt).left, ⊤)) ≠ 0 := by
    intro h
    apply hy1
    apply baseScalar_pt_injective (E := E)
    rw [map_add, map_one, map_zero, ← h, one_mul]
  obtain ⟨W, hW⟩ := (hfb (1 + 1 * jE y)).resolve_left hne
  have hR := hrel (VectorGroup.scalarPoint _ pt 1) (VectorGroup.scalarPoint _ pt (jE y))
    (VectorGroup.scalarPoint _ pt (↑W⁻¹ * 1)) (VectorGroup.scalarPoint _ pt (↑W⁻¹ * jE y)) W
    (by simp only [RootCell.crd, VectorGroup.coordinates_scalarPoint]; exact hW)
    (by simp only [RootCell.crd, VectorGroup.coordinates_scalarPoint])
    (by simp only [RootCell.crd, VectorGroup.coordinates_scalarPoint])
  simp only [RootCell.RelationAt, LocalSplitCell.scalarPoint_comp_eq_rootPoint,
    LocalSplitCell.rootPoint_scaleHom, map_zero, zero_mul, LocalSplitCell.rootPoint_zero,
    mul_one, one_mul] at hR
  let s : pt ⟶ p.torus.X :=
    (Gm.pointsEquiv _ pt).symm W ≫ (CommGroupScheme.groupHom χv).hom.hom
  have htt : (Gm.pointsEquiv _ pt).symm W ≫ (CommGroupScheme.groupHom χv).hom.hom ≫
      p.inclusion.hom.hom = s ≫ p.inclusion.hom.hom := (Category.assoc _ _ _).symm
  rw [htt] at hR
  have hcent : s ≫ p.inclusion.hom.hom ∈ centralizerPoints p.inclusion := by
    rw [← torusCentralizer_carrier_base]
    exact range_le_torusCentralizer p.inclusion _ ⟨s, rfl⟩
  have hmemu : ∀ c, LocalSplitCell.rootPoint u pt c ∈
      (RelativeRoot.subgroup p.inclusion α).carrier pt := fun c => by
    rw [← hur.2]
    exact ⟨_, rfl⟩
  let n : normalizerPoints p.inclusion :=
    ⟨s ≫ p.inclusion.hom.hom, centralizerPoints_le_normalizerPoints p.inclusion hcent⟩
  have hn : n.val = LocalSplitCell.rootPoint u pt (1 - ↑W⁻¹) * (1 : pt ⟶ H.X) := by
    change s ≫ p.inclusion.hom.hom = _
    rw [mul_one, sub_eq_add_neg, LocalSplitCell.rootPoint_add, LocalSplitCell.rootPoint_neg,
      hR, mul_inv_cancel_right]
  have h1 := RelativeRoot.normalizer_eq_one_of_mul_opposite p.inclusion p.isSplitTorus hα n
    (hmemu _) (Subgroup.one_mem _) hn
  have h2 : LocalSplitCell.rootPoint u pt (1 - ↑W⁻¹) = LocalSplitCell.rootPoint u pt 0 := by
    rw [LocalSplitCell.rootPoint_zero, ← mul_one (LocalSplitCell.rootPoint u pt _), ← hn, h1]
    rfl
  have h3 := SplitBigCell.rootPoint_injective hur pt h2
  have hW1 : (W : Γ((pt).left, ⊤)) = 1 := by
    have h4 : (↑W⁻¹ : Γ((pt).left, ⊤)) = 1 := (sub_eq_zero.mp h3).symm
    have h5 : (W : Γ((pt).left, ⊤)) * ↑W⁻¹ = 1 := Units.mul_inv W
    rwa [h4, mul_one] at h5
  apply hy
  apply baseScalar_pt_injective (E := E)
  rw [map_zero]
  have h5 : (1 + 1 * jE y : Γ((pt).left, ⊤)) = 1 + 0 := by rw [← hW, hW1, add_zero]
  rw [one_mul] at h5
  exact add_left_cancel h5

/-- The negative maps of Kostant root maps with unit coefficients are, up to a sign, the
root maps of any Chevalley model of the pinning at the reflected root. -/
theorem KostantRootMaps.neg_eq_chevalley (m : KostantRootMaps p (fun _ => 1))
    {D : SplitExistence.ChevalleyData p.rootDatum p.base} (M : D.ChevGroup E)
    (a : p.base.support) (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) :
    ∃ ε : ℤˣ, m.neg a = LocalSplitCell.scaleHom ((ε : ℤ) : E) ≫
      (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom := by
  have : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  have : p.rootDatum.IsReduced := p.isReduced
  have : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  have : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  let jE := LocalSplitCell.baseScalar (R := E) pt
  have hα : p.rootDatum.root a ≠ 0 := (p.root_mem_relativeRoots a).1
  have hroot : p.rootDatum.root (p.rootDatum.reflectionPerm a a) = -p.rootDatum.root a := by
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
  have hur := (p.chevalleyRootParametrization M a.val).represents
  have hvr : (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root a)).IsRepresentedBy
      (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom := by
    rw [← hroot]; exact (p.chevalleyRootParametrization M _).represents
  have hve : VectorGroup.IsTorusEquivariant p.inclusion
      (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom
      (-p.rootDatum.root a) := by
    rw [← hroot]; exact (p.chevalleyRootParametrization M _).torus_equivariant
  obtain ⟨l, hl⟩ := exists_eq_scaleHom_comp_of_factor (neg_ne_zero.mpr hα) hvr hve
    (m.neg_weight a)
  have hrel := m.relation a pt
  rw [KostantRootMaps.pos_eq_chevalley m M a, hl] at hrel
  obtain ⟨y, hy, hy1⟩ := hE
  have hl0 : l ≠ 0 := ne_zero_of_relationOver hα hur hrel hy hy1
  have hxr := isRepresentedBy_scaleHom_comp hvr hl0
  have hxe := m.neg_weight a
  rw [hl] at hxe
  have : IsAffineHom M.H.X.hom := M.affine
  have : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
  have : Smooth M.H.X.hom := M.smooth
  have : Mono M.t.hom.hom.left := (p.chevalleyPinning M).isMaximalTorus.2.1.mono
  obtain ⟨ε, hε⟩ := M.exists_isOppositeFactorPair_rootPt a.val (1 : Eˣ)
  have hpair := (Geometry.Building.DatumTransport.isOppositeFactorPair_transport_iff
    (p.chevalleyIso M).torusIso (p.chevalleyIso M).groupIso (p.chevalleyIso_square M)
    _ _ _).2 hε
  rw [p.chevalleyIso_root M a.val] at hpair
  have hpt (j : p.rootIndex) (s : E) :
      rationalPoints.map (p.chevalleyIso M).groupIso.hom (M.rootPt j s) =
        LocalSplitCell.rootPoint (p.chevalleyRootParametrization M j).hom pt (jE s) := by
    rw [← p.chevalleyRootCoordEquiv_apply, ← p.chevalleyRootParametrization_rationalPoint]
    rfl
  simp only [hpt, Units.val_one, inv_one, mul_one] at hpair
  have hz : LocalSplitCell.rootPoint
      (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom pt
        (jE ((ε : ℤ) : E)) =
      LocalSplitCell.rootPoint (LocalSplitCell.scaleHom l ≫
        (p.chevalleyRootParametrization M (p.rootDatum.reflectionPerm a a)).hom) pt
          (jE (((ε : ℤ) : E) / l)) := by
    rw [LocalSplitCell.rootPoint_scaleHom]
    congr 1
    change jE _ = jE l * jE _
    rw [← map_mul]
    congr 1
    field_simp
  rw [hz] at hpair
  have hx1 : LocalSplitCell.rootPoint (p.chevalleyRootParametrization M a.val).hom pt (jE 1)
      ≠ 1 := by
    intro h
    rw [← LocalSplitCell.rootPoint_zero (p.chevalleyRootParametrization M a.val).hom pt] at h
    have h' := SplitBigCell.rootPoint_injective hur pt h
    exact one_ne_zero (baseScalar_pt_injective (E := E) (h'.trans (map_zero jE).symm))
  have h := LocalSplitCell.one_add_mul_eq_zero_of_isOppositeFactorPair p.isSplitTorus hα hur
    hxr hxe hrel hx1 hpair
  have h' : jE (1 + 1 * (((ε : ℤ) : E) / l)) = jE 0 := by
    simpa only [map_add, map_mul, map_zero, map_one] using h
  have h'' := baseScalar_pt_injective (E := E) h'
  have hl' : l = (((-ε : ℤˣ) : ℤ) : E) := by
    rw [one_mul] at h''
    field_simp at h''
    push_cast
    linear_combination h''
  exact ⟨-ε, by rw [hl, hl']⟩

section Matrices

open SplitExistence SplitExistence.ChevalleyData

variable {D : SplitExistence.ChevalleyData p.rootDatum p.base} (M : D.ChevGroup E)

local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth

/-- The ring map from integers, lifted to the universe of `E`. -/
def intLift (E : Type u) [Field E] : ULift.{u} ℤ →+* E :=
  (Int.castRingHom E).comp ULift.ringEquiv.toRingHom

theorem intLift_apply (n : ULift.{u} ℤ) : intLift E n = (n.down : E) := rfl

/-- The matrices with integral entries and integral inverse. -/
abbrev integralGL (E : Type u) [Field E] (n : ℕ) : Subgroup (GL (Fin n) E) :=
  (Matrix.GeneralLinearGroup.map (intLift E)).range

/-- The matrix of an `E`-point of `H` in a Chevalley model of the pinning, read through the
pinned comparison isomorphism. -/
def modelMatrix (g : Lie.AffinePoints H E) : GL (Fin D.n) E :=
  GeneralLinear.affinePointsEquiv (Fin D.n) (CommRingCat.of E) (CommAlgCat.of E E)
    (g ≫ ((p.chevalleyIso M).groupIso.inv ≫ M.i).hom.hom)

theorem modelMatrix_mul (g g' : Lie.AffinePoints H E) :
    modelMatrix M (g * g') = modelMatrix M g * modelMatrix M g' := by
  unfold modelMatrix
  rw [MonObj.mul_comp, map_mul]

theorem modelMatrix_one : modelMatrix M (1 : Lie.AffinePoints H E) = 1 := by
  unfold modelMatrix
  rw [MonObj.one_comp, map_one]

set_option quotPrecheck false in
local notation "Zs" => (algSpec (CommRingCat.of E)).obj (Opposite.op (CommAlgCat.of E E))

theorem modelMatrix_rootPoint (j : p.rootIndex) (c : Γ((Zs).left, ⊤)) :
    modelMatrix M (LocalSplitCell.rootPoint (p.chevalleyRootParametrization M j).hom Zs c) =
      D.x j ((affSecEquiv E (CommAlgCat.of E E)).symm c) := by
  have hc : (p.chevalleyRootParametrization M j).hom ≫
      ((p.chevalleyIso M).groupIso.inv ≫ M.i) = D.rootToGL E j := by
    change (M.u j ≫ (p.chevalleyIso M).groupIso.hom) ≫ ((p.chevalleyIso M).groupIso.inv ≫ M.i) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, M.u_comp]
  unfold modelMatrix
  rw [LocalSplitCell.rootPoint, Category.assoc, ← Grp.comp_hom_hom, hc,
    D.affinePointsEquiv_rootToGL]
  congr 1
  rw [RingEquiv.eq_symm_apply, ← gaCoord_eq_affine]
  exact gaCoord_scalarPoint (k := E) _ _

theorem modelMatrix_simpleRootPoint (j : p.rootIndex) (n : ℤ) (t : E) :
    modelMatrix M (simpleRootPoint (LocalSplitCell.scaleHom (n : E) ≫
      (p.chevalleyRootParametrization M j).hom) t) = D.x j (n * t) := by
  rw [simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint]
  change modelMatrix M (LocalSplitCell.rootPoint (LocalSplitCell.scaleHom (n : E) ≫
    (p.chevalleyRootParametrization M j).hom) Zs _) = _
  rw [LocalSplitCell.rootPoint_scaleHom, modelMatrix_rootPoint, map_intCast, map_mul,
    map_intCast]
  congr 2
  exact (affSecEquiv E (CommAlgCat.of E E)).symm_apply_apply t

/-- Root elements at integer parameters are images of integral matrices. -/
theorem x_mem_range_map (j : p.rootIndex) {s : E} (hs : ∃ n : ℤ, s = n) :
    D.x j s ∈ integralGL E D.n := by
  obtain ⟨n, rfl⟩ := hs
  exact ⟨D.x (K := ULift.{u} ℤ) j (ULift.up n), by rw [D.x_map]; rfl⟩

/-- The positive-negative-positive representatives of Kostant root maps with unit
coefficients have integral matrices in every Chevalley model. -/
theorem modelMatrix_simpleLift_mem (m : KostantRootMaps p (fun _ => 1))
    (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) (a : p.base.support) :
    modelMatrix M (m.simpleLift a) ∈ integralGL E D.n := by
  obtain ⟨ε, hε⟩ := KostantRootMaps.neg_eq_chevalley m M a hE
  have hpos : m.pos a = LocalSplitCell.scaleHom (((1 : ℤ)) : E) ≫
      (p.chevalleyRootParametrization M a.val).hom := by
    rw [Int.cast_one, LocalSplitCell.scaleHom_one, Category.id_comp]
    exact KostantRootMaps.pos_eq_chevalley m M a
  rw [KostantRootMaps.simpleLift, modelMatrix_mul, modelMatrix_mul, hpos, hε,
    modelMatrix_simpleRootPoint, modelMatrix_simpleRootPoint]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ?_ ?_) ?_
  · exact x_mem_range_map (D := D) _ ⟨1, by push_cast; ring⟩
  · exact x_mem_range_map (D := D) _ ⟨-(ε : ℤ), by push_cast; ring⟩
  · exact x_mem_range_map (D := D) _ ⟨1, by push_cast; ring⟩

/-- Products of such representatives have integral matrices. -/
theorem modelMatrix_prod_mem (m : KostantRootMaps p (fun _ => 1))
    (hE : ∃ y : E, y ≠ 0 ∧ 1 + y ≠ 0) (l : List (Lie.AffinePoints H E))
    (hl : ∀ g ∈ l, ∃ a, g = m.simpleLift a) :
    modelMatrix M l.prod ∈ integralGL E D.n := by
  induction l with
  | nil => rw [List.prod_nil, modelMatrix_one]; exact Subgroup.one_mem _
  | cons g l ih =>
    rw [List.prod_cons, modelMatrix_mul]
    obtain ⟨a, rfl⟩ := hl g List.mem_cons_self
    exact Subgroup.mul_mem _ (modelMatrix_simpleLift_mem M m hE a)
      (ih fun g' hg' => hl g' (List.mem_cons_of_mem _ hg'))

/-- The differential of a raw Chevalley root map at the standard tangent vector is the
model's root Lie element. -/
theorem targetMapLinear_u_standardEpsilon (j : p.rootIndex) :
    Lie.targetMapLinear (M.u j) E (VectorGroup.standardEpsilon E) = M.rootLie j := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change (VectorGroup.standardEpsilon E).toMul.val ≫ (M.u j).hom.hom =
    epsPoint ≫ (M.u j).hom.hom
  congr 1
  rw [VectorGroup.standardEpsilon_val_eq_scalarPoint]
  apply (gaAffineEquiv (k := E) (DualNumber E)).injective
  rw [epsPoint, MulEquiv.apply_symm_apply]
  apply Multiplicative.toAdd.injective
  funext i
  rw [Subsingleton.elim i 0]
  apply (affSecEquiv E (CommAlgCat.of E (DualNumber E))).injective
  rw [← gaCoord_eq_affine, gaCoord_scalarPoint]
  rfl

/-- The pinned root vectors have the integral matrices `e_a` in every Chevalley model. -/
theorem lieMat_rootVector (a : p.base.support) :
    M.lieMat E (Lie.targetMapLinear (p.chevalleyIso M).groupIso.inv E
      (p.pinning.rootVector a)) = D.eF a.val := by
  rw [← p.chevalleyRootParametrization_derivative M a]
  change M.lieMat E (Lie.targetMapLinear (p.chevalleyIso M).groupIso.inv E
    (Lie.targetMapLinear (M.u a.val ≫ (p.chevalleyIso M).groupIso.hom) E
      (VectorGroup.standardEpsilon E))) = _
  rw [show Lie.targetMapLinear (p.chevalleyIso M).groupIso.inv E
      (Lie.targetMapLinear (M.u a.val ≫ (p.chevalleyIso M).groupIso.hom) E
        (VectorGroup.standardEpsilon E)) =
      Lie.targetMapLinear ((M.u a.val ≫ (p.chevalleyIso M).groupIso.hom) ≫
        (p.chevalleyIso M).groupIso.inv) E (VectorGroup.standardEpsilon E) by
      rw [Lie.targetMapLinear_comp (M.u a.val ≫ (p.chevalleyIso M).groupIso.hom),
        LinearMap.comp_apply],
    Category.assoc, Iso.hom_inv_id, Category.comp_id, targetMapLinear_u_standardEpsilon,
    M.lieMat_rootLie]

/-- Conjugating a pinned root vector by a point with integral model matrix gives an
integral matrix. -/
theorem lieMat_adjoint_rootVector_integral (g : Lie.AffinePoints H E)
    (hg : modelMatrix M g ∈ integralGL E D.n)
    (a : p.base.support) :
    ∃ A : Matrix (Fin D.n) (Fin D.n) ℤ,
      M.lieMat E (Lie.targetMapLinear (p.chevalleyIso M).groupIso.inv E
        (adjoint H E g (p.pinning.rootVector a))) = A.map (Int.castRingHom E) := by
  obtain ⟨B, hB⟩ := hg
  have hg' : GeneralLinear.affinePointsEquiv (Fin D.n) (CommRingCat.of E) (CommAlgCat.of E E)
      ((g ≫ (p.chevalleyIso M).groupIso.inv.hom.hom) ≫ M.i.hom.hom) = modelMatrix M g := by
    unfold modelMatrix
    rw [Category.assoc, ← Grp.comp_hom_hom]
  refine ⟨(B : Matrix (Fin D.n) (Fin D.n) (ULift.{u} ℤ)).map ULift.down * D.e a.val 1 *
    ((B⁻¹ : GL (Fin D.n) (ULift.{u} ℤ)) : Matrix (Fin D.n) (Fin D.n) (ULift.{u} ℤ)).map
      ULift.down, ?_⟩
  rw [targetMapLinear_adjoint, ChevGroup.lieMat_adjoint, lieMat_rootVector, hg', ← hB,
    ← map_inv, Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
  rfl

end Matrices

end RootMaps

section Words

/-- A field with infinitely many elements contains `y` with `y ≠ 0` and `1 + y ≠ 0`. -/
theorem exists_ne_zero_one_add_ne_zero (L : Type*) [Field L] [Infinite L] :
    ∃ y : L, y ≠ 0 ∧ 1 + y ≠ 0 := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset L)
  refine ⟨y, fun h => hy (by simp [h]), fun h => hy ?_⟩
  have e : y = -1 := by linear_combination h
  simp [e]

/-- Natural numbers have nonnegative additive valuation. -/
theorem zero_le_addValuation_natCast {L : Type*} [Ring L] (v : AddValuation L (WithTop ℝ))
    (n : ℕ) : 0 ≤ v n := by
  induction n with
  | zero => rw [Nat.cast_zero, AddValuation.map_zero]; exact le_top
  | succ n ih =>
    rw [Nat.cast_succ]
    exact le_trans (le_min ih (le_of_eq (AddValuation.map_one v).symm)) (AddValuation.map_add v _ _)

/-- Integers have nonnegative additive valuation. -/
theorem zero_le_addValuation_intCast {L : Type*} [Ring L] (v : AddValuation L (WithTop ℝ))
    (n : ℤ) : 0 ≤ v n := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_natCast, Int.cast_natCast]; exact zero_le_addValuation_natCast v n
  | negSucc n =>
    rw [Int.cast_negSucc, AddValuation.map_neg]
    exact zero_le_addValuation_natCast v (n + 1)

variable {D : BasedDatum.{i,x,y}} {W : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F
local notation "ord" => LocalField.algebraicExtensionAddValuation F K
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

local instance extAffine {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] : IsAffineHom (extG G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

namespace Chart

/-- In every Chevalley model of the pinning, the root vectors of a chart presented by words
have matrices with integer entries. -/
theorem FromWords.lieMat_raw_integral {M : Chart W P} {w : Words W} (hw : M.FromWords w)
    {Dc : SplitExistence.ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    (Mc : Dc.ChevGroup K) (a : W) :
    ∃ Z : Matrix (Fin Dc.n) (Fin Dc.n) ℤ,
      Mc.lieMat K (Lie.targetMapLinear (M.p.toSplitPinning.chevalleyIso Mc).groupIso.inv K
        (M.raw a)) = Z.map (Int.castRingHom K) := by
  have := infinite_of_isSepClosed K
  obtain ⟨b, m, -, hraw⟩ := hw
  rw [hraw a]
  refine lieMat_adjoint_rootVector_integral Mc _ ?_ _
  refine modelMatrix_prod_mem Mc m (exists_ne_zero_one_add_ne_zero K) _ ?_
  intro g hg
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hg
  exact ⟨b j, rfl⟩

/-- In every Chevalley model of the pinning, the matrix entries of the root vectors of a chart
presented by words have nonnegative valuation. -/
theorem FromWords.ord_lieMat_raw {M : Chart W P} {w : Words W} (hw : M.FromWords w)
    {Dc : SplitExistence.ChevalleyData M.p.toSplitPinning.rootDatum M.p.toSplitPinning.base}
    (Mc : Dc.ChevGroup K) (a : W) (c c' : Fin Dc.n) :
    0 ≤ ord ((Mc.lieMat K (Lie.targetMapLinear (M.p.toSplitPinning.chevalleyIso Mc).groupIso.inv K
      (M.raw a))) c c') := by
  obtain ⟨Z, hZ⟩ := Chart.FromWords.lieMat_raw_integral hw Mc a
  rw [hZ]
  exact zero_le_addValuation_intCast _ (Z c c')

end Chart

end Words

end Langlands.Endoscopy.Weighted.Facet
