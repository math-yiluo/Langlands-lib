import Langlands.Endoscopy.TransferFactor.SimpleTitsComparison
import Langlands.Endoscopy.Weighted.FacetWordIntegrality
import Langlands.GroupScheme.Rational.SteinbergCanonicalGaloisTransport
import Langlands.GroupScheme.Rational.RootFactorPairConsequences
import Langlands.GroupScheme.Rational.AdjacentSimpleRootCommutator
import Langlands.Endoscopy.TransferFactor.TorusConjugationDescent

/-! # Rank-one comparison and Galois transport of simple Tits representatives -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

private local instance simpleTitsComparisonMono {K : Type u} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] (p : SplitPinning G) :
    Mono p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1.mono

private local instance simpleTitsVectorAffine {K : Type u} [Field K] :
    IsAffineHom (VectorGroup.groupScheme (CommRingCat.of K) 1).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of K) 1

private local instance simpleTitsAdditiveAffine {K : Type u} [Field K] :
    IsAffineHom (AdditiveGroup K).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of K) 1

namespace SimpleTitsComparison

section Split

variable {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The standard epsilon vector of the additive line is the unit tangent vector used in
`IsNormalizedRootHom`. -/
theorem standardEpsilon_toMul_eq :
    (VectorGroup.standardEpsilon K).toMul =
      PolynomialPoint.vectorTangent (k := K) (A := K) (n := 1) (fun _ => 1) := by
  apply Subtype.ext
  rw [VectorGroup.standardEpsilon_val_eq_scalarPoint, VectorGroup.scalarPoint_eq_algSpec_aeval,
    PolynomialPoint.vectorPoint_eq_aeval
      (PolynomialPoint.vectorTangent (k := K) (A := K) (n := 1) (fun _ => 1)).val,
    PolynomialPoint.vectorCoordinates_vectorTangent]

/-- The derivative condition of `IsNormalizedRootHom`, in the linear form used by
normalized root parametrizations. -/
theorem targetMapLinear_standardEpsilon {a : p.base.support} {x : AdditiveGroup K ⟶ G}
    (hx : IsNormalizedRootHom p.inclusion (p.rootDatum.root a) (pinnedRootVector p a) x) :
    Lie.targetMapLinear x (CommRingCat.of K) (VectorGroup.standardEpsilon K) =
      p.pinning.rootVector a := by
  apply Additive.toMul.injective
  apply Subtype.ext
  change (VectorGroup.standardEpsilon K).toMul.val ≫ x.hom.hom =
    (p.pinning.rootVector a).toMul.val
  rw [standardEpsilon_toMul_eq]
  exact hx.2

/-- A normalized root parametrization gives a normalized root homomorphism. -/
theorem isNormalizedRootHom_hom {a : p.base.support} (X : p.NormalizedRootParametrization a) :
    IsNormalizedRootHom p.inclusion (p.rootDatum.root a) (pinnedRootVector p a) X.hom := by
  refine ⟨X.torus_equivariant, ?_⟩
  rw [← standardEpsilon_toMul_eq]
  exact congrArg (fun z : Additive (G.lieKernel (CommRingCat.of K)) => z.toMul.val) X.derivative

/-- A normalized root homomorphism is the homomorphism of the normalized root
parametrization. -/
theorem eq_hom_of_isNormalizedRootHom {a : p.base.support}
    (X : p.NormalizedRootParametrization a) {x : AdditiveGroup K ⟶ G}
    (hx : IsNormalizedRootHom p.inclusion (p.rootDatum.root a) (pinnedRootVector p a) x) :
    x = X.hom := by
  have hr := X.represents
  have hrange := MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant p.inclusion
    (p.rootDatum.root a) x hx.1
  let q := hr.factorHom x hrange
  have hq : q ≫ X.hom = x := hr.factorHom_comp _ _
  have : Mono X.hom.hom.hom := X.represents.1
  have hc (T : Over (Spec (CommRingCat.of K)))
      (w : T ⟶ (VectorGroup.groupScheme (CommRingCat.of K) 1).X) :
      (w ≫ q.hom.hom) ≫ X.hom.hom.hom = w ≫ x.hom.hom := by
    rw [Category.assoc, ← Grp.comp_hom_hom, hq]
  have hequiv : ∀ (T : Over (Spec (CommRingCat.of K))) (t : T ⟶ p.torus.X)
      (v : T ⟶ (VectorGroup.groupScheme (CommRingCat.of K) 1).X),
      (VectorGroup.weightAction (p.rootDatum.root a)).act t v ≫ q.hom.hom =
        (VectorGroup.weightAction (p.rootDatum.root a)).act t (v ≫ q.hom.hom) := by
    intro T t v
    apply (cancel_mono X.hom.hom.hom).mp
    rw [hc, Weighted.Facet.weightAction_comp_of_isTorusEquivariant hx.1,
      Weighted.Facet.weightAction_comp_of_isTorusEquivariant X.torus_equivariant, hc]
  have hlin := Weighted.Facet.isCoordinateLinear_of_equivariant p.isSplitTorus
    (p.rootDatum.ne_zero a)
    (VectorGroup.isWeightVectorCoordinates_weightAction (n := 1) (p.rootDatum.root a)) hequiv
  have he : Lie.targetMapLinear q (CommRingCat.of K) (VectorGroup.standardEpsilon K) =
      VectorGroup.standardEpsilon K := by
    apply Lie.targetMapLinear_injective X.hom (CommRingCat.of K)
    rw [← LinearMap.comp_apply, ← Lie.targetMapLinear_comp, hq, X.derivative,
      targetMapLinear_standardEpsilon p hx]
  have hid : q = 𝟙 _ :=
    RelativeRoot.eq_id_of_coordinateLinear_of_targetMapLinear_eq_self
      VectorGroup.isNaturalVectorCoordinates hlin (fun z => by
        obtain ⟨c, rfl⟩ := Weighted.Facet.exists_smul_standardEpsilon' z
        rw [map_smul, he])
  rw [← hq, hid, Category.id_comp]

/-- The value at one of a normalized root homomorphism is the normalized unit point. -/
theorem rootPoint_one_eq_unitPoint {a : p.base.support}
    (X : p.NormalizedRootParametrization a) {x : AdditiveGroup K ⟶ G}
    (hx : IsNormalizedRootHom p.inclusion (p.rootDatum.root a) (pinnedRootVector p a) x) :
    rootPoint x 1 = X.unitPoint := by
  rw [eq_hom_of_isNormalizedRootHom p X hx]
  rfl

/-- **Rank-one comparison.** A simple Tits element is the pinned lift, or else `2 = 0`
and it is the identity. -/
theorem eq_titsNormalizerPoint_or (a : p.base.support)
    (n : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶ G.X) (hn : IsSimpleTitsElement p a n) :
    n = (p.titsNormalizerPoint a).val ∨ ((2 : K) = 0 ∧ n = 1) := by
  obtain ⟨x, y, hx, hy, hn, hN⟩ := hn
  let X := p.normalizedSimpleRootParametrizations a
  have hu : rootPoint x 1 = X.unitPoint := rootPoint_one_eq_unitPoint p X hx
  rw [hu] at hn
  have hN' : n ∈ normalizerPoints p.inclusion := hN
  have hα : p.rootDatum.root a ≠ 0 := p.rootDatum.ne_zero a
  have huα : X.unitPoint ∈
      (RelativeRoot.subgroup p.inclusion (p.rootDatum.root a)).carrier (Over.mk (𝟙 _)) :=
    X.unitPoint_mem
  have hv : rootPoint y (-1) ∈
      (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root a)).carrier (Over.mk (𝟙 _)) :=
    MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant p.inclusion _ y hy _
      (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩)
  let N : normalizerPoints p.inclusion := ⟨n, hN'⟩
  by_cases hv1 : rootPoint y (-1) = 1
  · -- The opposite factor is trivial: `n = x(1)²` lies in a root subgroup.
    right
    have hn' : n = X.unitPoint * X.unitPoint := by rw [hn, hv1, mul_one]
    have h1 : N = 1 := RelativeRoot.normalizer_eq_one_of_mul_opposite p.inclusion
      p.isSplitTorus hα N (Subgroup.mul_mem _ huα huα) (Subgroup.one_mem _)
      (by rw [mul_one]; exact hn')
    have hn1 : n = 1 := congrArg Subtype.val h1
    refine ⟨?_, hn1⟩
    have h2 : X.toRootParametrization.rationalPoint (1 + 1) = 1 := by
      rw [SplitPinning.RootParametrization.rationalPoint_add]
      exact hn'.symm.trans hn1
    by_contra h
    exact X.toRootParametrization.rationalPoint_ne_one (by rwa [one_add_one_eq_two]) h2
  · -- The opposite factor is nontrivial: compare opposite pairs.
    left
    have hneg : -(-p.rootDatum.root a) = p.rootDatum.root a := neg_neg _
    have huα' : X.unitPoint ∈
        (RelativeRoot.subgroup p.inclusion (-(-p.rootDatum.root a))).carrier
          (Over.mk (𝟙 _)) := by
      rw [hneg]
      exact huα
    have hpair : RelativeRoot.IsOppositeFactorPair p.inclusion (-p.rootDatum.root a)
        (rootPoint y (-1)) (X.unitPoint, X.unitPoint) :=
      ⟨huα', huα', by rw [← hn]; exact hN'⟩
    have hflip := hpair.weylAction_eq_neg p.inclusion p.isSplitTorus (neg_ne_zero.mpr hα) hv hv1
    have hNeq : N = ⟨X.unitPoint * rootPoint y (-1) * X.unitPoint, hpair.2.2⟩ := Subtype.ext hn
    have hflip' : weylAction p.inclusion N (-p.rootDatum.root a) = -(-p.rootDatum.root a) := by
      rw [hNeq]
      exact hflip
    have hNα : weylAction p.inclusion N (p.rootDatum.root a) = -p.rootDatum.root a := by
      have hneg' : weylAction p.inclusion N (-p.rootDatum.root a) =
          -weylAction p.inclusion N (p.rootDatum.root a) :=
        (weylAction p.inclusion N).toLinearMap.map_neg _
      rw [hneg', hneg] at hflip'
      rw [← neg_neg (weylAction p.inclusion N (p.rootDatum.root a)), hflip']
    have hNinv : weylAction p.inclusion N⁻¹ (p.rootDatum.root a) = -p.rootDatum.root a := by
      calc weylAction p.inclusion N⁻¹ (p.rootDatum.root a)
          = weylAction p.inclusion N⁻¹
              (-(weylAction p.inclusion N (p.rootDatum.root a))) := by rw [hNα, neg_neg]
        _ = -(weylAction p.inclusion N⁻¹ (weylAction p.inclusion N (p.rootDatum.root a))) :=
            (weylAction p.inclusion N⁻¹).toLinearMap.map_neg _
        _ = -p.rootDatum.root a := by
            rw [map_inv]
            exact congrArg Neg.neg ((weylAction p.inclusion N).symm_apply_apply _)
    have hq2 : n⁻¹ * X.unitPoint * n ∈
        (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root a)).carrier (Over.mk (𝟙 _)) := by
      have h := RelativeRoot.normalizer_conj_mem p.inclusion (p.rootDatum.root a) N⁻¹ huα
      simp only [GroupScheme.constantPoint_self, Subgroup.coe_inv, inv_inv, hNinv] at h
      exact h
    have hprod : rootPoint y (-1) * X.unitPoint * (n⁻¹ * X.unitPoint * n) = n := by
      rw [hn]
      group
    have hpair2 : RelativeRoot.IsOppositeFactorPair p.inclusion (p.rootDatum.root a)
        X.unitPoint (rootPoint y (-1), n⁻¹ * X.unitPoint * n) :=
      ⟨hv, hq2, by rw [hprod]; exact hN'⟩
    have heq := X.eq_oppositeFactorPair hpair2
    change n = X.reflectionRepresentative.point
    rw [X.reflectionRepresentative_point, ← heq]
    exact hprod.symm

end Split

section Galois

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))}

local instance simpleTitsComparisonBaseChangeAffine [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- The Galois action on `G(K)` corresponds to coefficient conjugation of rational points
of the base change. -/
theorem smul_basePoints (σ : K ≃ₐ[F] K)
    (x : Over.mk (𝟙 (Spec (CommRingCat.of K))) ⟶
      ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X) :
    σ • basePoints F K G x =
      basePoints F K G (GaloisPointComparison.rationalConjugate F K G σ x) := by
  rw [basePoints_eq_baseChangeCoeffEquiv', basePoints_eq_baseChangeCoeffEquiv',
    GaloisPointComparison.baseChangeCoeffEquiv_rationalConjugate]
  rfl

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G)

/-- The Galois action on root indices transports roots by the Galois representation on
characters. -/
theorem root_galoisAction (σ : K ≃ₐ[F] K) (j : d.rootIndex) :
    d.toSplitPinning.rootDatum.root ((d.galoisAction σ).indexEquiv j) =
      characterLattice.galoisRepresentation F K d.torus σ
        (d.toSplitPinning.rootDatum.root j) := by
  rw [← RootPairing.Hom.root_weightMap_apply]
  rfl

/-- **Galois transport.** Under a rational splitting, the Galois action carries the pinned
lift of a simple root to the pinned lift of its Galois image. -/
theorem smul_titsNormalizerPoint (hd : IsRationalSplitting d) (σ : K ≃ₐ[F] K)
    (a b : d.toSplitPinning.base.support) (hab : (d.galoisAction σ).indexEquiv a = b) :
    σ • basePoints F K G (d.toSplitPinning.titsNormalizerPoint a).val =
      basePoints F K G (d.toSplitPinning.titsNormalizerPoint b).val := by
  let p := d.toSplitPinning
  let X := p.normalizedSimpleRootParametrizations
  have hT : p.inclusion = CommGroupScheme.groupHom (Iso.refl p.torus).hom ≫
      (GroupScheme.baseChange (algebraBaseMap F K)).map d.inclusion := by
    have hid : CommGroupScheme.groupHom (𝟙 p.torus) = 𝟙 p.torus.toGrp := rfl
    rw [Iso.refl_hom, hid, Category.id_comp]
    rfl
  have hroot : characterLattice.congr (Iso.refl p.torus) (p.rootDatum.root b) =
      characterLattice.galoisRepresentation F K d.torus σ
        (characterLattice.congr (Iso.refl p.torus) (p.rootDatum.root a)) := by
    simp only [characterLattice.congr_apply, Iso.refl_inv, Category.id_comp]
    rw [← hab]
    exact root_galoisAction d σ a.val
  have hunit : GaloisPointComparison.rationalConjugate F K G σ (X a).unitPoint =
      (X b).unitPoint := by
    have h := hd.2 σ a b (X a).hom (X b).hom hab (isNormalizedRootHom_hom p (X a))
      (isNormalizedRootHom_hom p (X b)) 1
    rw [map_one, smul_basePoints] at h
    exact (basePoints F K G).injective h
  have h := SplitPinning.NormalizedRootParametrization.reflectionRepresentative_rationalConjugate
    F K d.inclusion p (Iso.refl p.torus) hT (X a) (X b) σ hroot hunit
  rw [smul_basePoints]
  exact congrArg (basePoints F K G) h

end Galois

end SimpleTitsComparison

open SimpleTitsComparison in
/-- Rank-one comparison of simple Tits elements with the pinned lifts, and Galois transport
of the pinned lifts, for a rational splitting. -/
theorem simpleTitsComparison : SimpleTitsComparisonStatement.{u} := by
  intro F K _ _ _ _ G _ _ d hd
  exact ⟨fun a n hn => eq_titsNormalizerPoint_or d.toSplitPinning a n hn,
    fun σ a b hab => smul_titsNormalizerPoint d hd σ a b hab⟩

end Langlands.Endoscopy.TransferFactor
