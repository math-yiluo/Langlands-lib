import Langlands.Ngo.PrincipalBorelIdentificationProof
import Langlands.Ngo.GoodCharacteristic
import Langlands.Algebra.SymmetricAlgebraIntegralCharacter
import Langlands.GroupScheme.Reductive.PinnedGeometricBorel
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.Lie.VectorMapProof
import Langlands.GroupScheme.Lie.VectorAction
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.HomogeneousQuotientProof
import Langlands.GroupScheme.ParabolicQuotientProperProof
import Langlands.GroupScheme.SchemeActionRationalOrbit
import Langlands.Ngo.ChevalleyDominance

/-! # Geometric conjugation into the negative Borel Lie algebra -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The strictly negative grades are the positive weights of the reversed cocharacter. -/
theorem negativeWeights_eq_negativeGrades :
    (⨆ n : ℕ, weightSpace (Dynamic.oppositeCocharacter p.positiveGm) (Gm.powerHom _ (n + 1))) =
      ⨆ n : ℕ, principalGrade p (-((n : ℤ) + 1)) := by
  have := p.isConnectedReductive.smooth
  rw [SplitPinning.positiveGm, ← groupHom_neg_comp_eq_oppositeCocharacter,
    iSup_nat_succ_weightSpace_cocharacter p.isSplitTorus, iSup_pos_weightSpace_eq_iSup_roots,
    ← p.isRootDatum.2.1, iSup_range]
  have hneg (i : p.rootIndex) : 0 < latticePairing p.torus (p.rootDatum.root i)
      (-p.positiveCocharacter) ↔ p.base.height i < 0 := by
    rw [map_neg, neg_pos, p.latticePairing_root_positiveCocharacter]
    exact ⟨fun h => neg_of_mul_neg_right h p.positiveScale_pos.le,
      fun h => mul_neg_of_pos_of_neg p.positiveScale_pos h⟩
  simp only [hneg]
  apply le_antisymm
  · refine iSup₂_le fun i hi => le_iSup_of_le (-p.base.height i - 1).toNat ?_
    rw [principalGrade, ite_eq_right (by omega)]
    exact le_iSup₂_of_le i (by omega) le_rfl
  · refine iSup_le fun n => ?_
    rw [principalGrade, ite_eq_right (by omega)]
    exact iSup₂_le fun i hi => le_iSup₂_of_le i (by omega) le_rfl

/-- The tangent space of the pinned negative Borel is the sum of the nonpositive grades. -/
theorem negativeBorelLie_eq_iSup :
    (SubgroupFunctor.range p.negativeBorelHom).lie k =
      ⨆ n : ℕ, principalGrade p (-(n : ℤ)) := by
  have := p.isConnectedReductive.smooth
  let ν := Dynamic.oppositeCocharacter p.positiveGm
  have hzero : weightSpace ν (Gm.powerHom _ 0) = principalGrade p 0 := by
    rw [principalGrade, ite_eq_left rfl, p.isRepresentedBy_centralizer_opposite.2]
    apply Submodule.ext
    intro X
    exact (dynamicLie k G ν X.toMul).1.symm
  rw [p.isRepresentedBy_negativeBorelHom.2]
  calc
    _ = ⨆ n : ℕ, weightSpace ν (Gm.powerHom _ n) := by
      apply Submodule.ext
      intro X
      exact (dynamicLie k G ν X.toMul).2.1
    _ = _ := by
      rw [← sup_iSup_nat_succ (fun n : ℕ => weightSpace ν (Gm.powerHom _ n)),
        ← sup_iSup_nat_succ (fun n : ℕ => principalGrade p (-(n : ℤ)))]
      simp only [Nat.cast_zero, Nat.cast_succ, neg_zero, hzero]
      rw [negativeWeights_eq_negativeGrades]

namespace BorelCoverage
open Langlands.GroupScheme.Lie

variable {B : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom B.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType B.X.hom]

/-- Extend a linear map on the ground-field kernels and evaluate it on a Lie point. -/
private def extend (r : Additive (lieKernel G k) →ₗ[k] Additive (lieKernel B k))
    (A : Type u) [CommRing A] [Algebra k A] :
    Additive (lieKernel G A) →ₗ[A] Additive (lieKernel B A) :=
  (kernelScalarExtension B A).toLinearMap.comp
    ((r.baseChange A).comp (kernelScalarExtension G A).symm.toLinearMap)

private theorem extend_base (r : Additive (lieKernel G k) →ₗ[k] Additive (lieKernel B k))
    (A : Type u) [CommRing A] [Algebra k A] (x : Additive (lieKernel G k)) :
    extend r A (lieKernelMapLinear G (Algebra.ofId k A) x) =
      lieKernelMapLinear B (Algebra.ofId k A) (r x) := by
  have hx : lieKernelMapLinear G (Algebra.ofId k A) x =
      kernelScalarExtension G A (1 ⊗ₜ x) := by rw [kernelScalarExtension_tmul, one_smul]
  rw [hx, extend, LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, LinearMap.baseChange_tmul,
    kernelScalarExtension_tmul, one_smul]

private theorem extend_natural (r : Additive (lieKernel G k) →ₗ[k] Additive (lieKernel B k))
    {A C : Type u} [CommRing A] [Algebra k A] [CommRing C] [Algebra k C] (f : A →ₐ[k] C)
    (x : Additive (lieKernel G A)) :
    lieKernelMapLinear B f (extend r A x) = extend r C (lieKernelMapLinear G f x) := by
  have hx := mem_span_range_lieKernelMapLinear G A x
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨z, rfl⟩ := hy
    have hm {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
        (w : Additive (lieKernel H k)) :
        lieKernelMapLinear H f (lieKernelMapLinear H (Algebra.ofId k A) w) =
          lieKernelMapLinear H (Algebra.ofId k C) w := by
      change Additive.ofMul (lieKernelMap H f (lieKernelMap H (Algebra.ofId k A) w.toMul)) = _
      have he : f.comp (Algebra.ofId k A) = Algebra.ofId k C := by
        exact Subsingleton.elim _ _
      rw [← lieKernelMap_comp, he]
      rfl
    rw [extend_base, hm, hm, extend_base]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, map_smulₛₗ, map_smulₛₗ, map_smul, hx]

/-- The differential of a subgroup inclusion is a closed immersion. A linear
retraction on Lie algebras extends to a retraction on the vector schemes. -/
theorem vectorMap_closed (i : B ⟶ G) [Mono i.hom.hom] :
    IsClosedImmersion (vectorMap i).left := by
  obtain ⟨r, hr⟩ := (targetMapLinear i k).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (targetMapLinear_injective i k))
  let q : vectorScheme G ⟶ vectorScheme B := vectorPoints B (functionAlgebra G)
    (extend r _ (universalVector G))
  have hq : vectorMap i ≫ q = 𝟙 _ := by
    apply vectorScheme_hom_ext B
    intro A _ _ x
    rw [← Category.assoc, vectorPoints_vectorMap, Category.comp_id]
    unfold q
    rw [vectorPoints_comp_vectorPoints, extend_natural, lieKernelMapLinear_universalVector]
    apply congrArg (vectorPoints B A)
    have hx := mem_span_range_lieKernelMapLinear B A x
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, rfl⟩ := hy
      rw [lieKernelHomLinear_map, extend_base, ← LinearMap.comp_apply r (targetMapLinear i k), hr, LinearMap.id_apply]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, map_smul, hx]
  have hsep : IsSeparated (q.left ≫ (vectorScheme B).hom) := by rw [Over.w]; infer_instance
  have : IsSeparated q.left := IsSeparated.of_comp _ (vectorScheme B).hom
  have : IsClosedImmersion ((vectorMap i).left ≫ q.left) := by
    rw [← Over.comp_left, hq, Over.id_left]; infer_instance
  exact IsClosedImmersion.of_comp _ q.left

section Geometry

private theorem lft_vector (J : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom J.X.hom] [Smooth J.X.hom] : LocallyOfFiniteType (vectorScheme J).hom := by
  change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap k (functionAlgebra J))))
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  apply RingHom.finiteType_algebraMap.mpr
  let : Module.Finite k (identityCotangent J) := finite_identityCotangent J
  exact Langlands.Algebra.SymmetricAlgebraCharacter.finiteType_symmetricAlgebra
    (k := k) (V := identityCotangent J)

private theorem lft_tensor {S : Scheme.{u}} (X Y : Over S)
    [LocallyOfFiniteType X.hom] [LocallyOfFiniteType Y.hom] :
    LocallyOfFiniteType (X ⊗ Y).hom := by
  rw [Over.tensorObj_hom]
  infer_instance

/-- A point of a scheme over a field has a geometric representative over that field. -/
theorem exists_geometric_point_over {X : Over (Spec (CommRingCat.of k))} (x : X.left) :
    ∃ (K : Type u) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K)
      (z : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ X),
      z.left (IsLocalRing.closedPoint K) = x := by
  let K := AlgebraicClosure (X.left.residueField x)
  let v := Spec.map (CommRingCat.ofHom (algebraMap (X.left.residueField x) K)) ≫
    X.left.fromSpecResidueField x
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (v ≫ X.hom)
  let : Algebra k K := φ.hom.toAlgebra
  refine ⟨K, inferInstance, inferInstance, inferInstance, Over.homMk v hφ.symm, ?_⟩
  exact Scheme.fromSpecResidueField_apply x _

private theorem lift_point {X Y : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) [LocallyOfFiniteType f.left]
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y)
    (hy : y.left (IsLocalRing.closedPoint K) ∈ Set.range f.left) :
    ∃ x, x ≫ f = y := by
  obtain ⟨x, hx⟩ := exists_rationalPoint_lift_of_mem_range f.left y.left hy
  refine ⟨Over.homMk x ?_, Over.OverMorphism.ext hx⟩
  rw [← Over.w f, ← Category.assoc, hx]
  exact Over.w y

private theorem quotient_tensor {S : Scheme.{u}} {X Y : Over S} (q : X ⟶ Y) (Z : Over S)
    [Smooth q.left] [Surjective q.left] :
    Topology.IsQuotientMap (q ▷ Z).left := by
  have hpb : IsPullback (q ▷ Z).left (pullback.fst X.hom Z.hom)
      (pullback.fst Y.hom Z.hom) q.left := by
    refine IsPullback.of_right (h₁₂ := pullback.snd Y.hom Z.hom) (h₂₂ := Y.hom)
      ?_ (Over.whiskerRight_left_fst q) (IsPullback.of_hasPullback Y.hom Z.hom).flip
    rw [Over.whiskerRight_left_snd, Over.w q]
    exact (IsPullback.of_hasPullback X.hom Z.hom).flip
  have : Smooth (q ▷ Z).left := MorphismProperty.of_isPullback (P := @Smooth) hpb.flip inferInstance
  have : Surjective (q ▷ Z).left :=
    MorphismProperty.of_isPullback (P := @Surjective) hpb.flip inferInstance
  exact (q ▷ Z).left.isOpenMap.isQuotientMap (q ▷ Z).left.continuous (q ▷ Z).left.surjective

end Geometry

private theorem range_iff_lift {X Y : Over (Spec (CommRingCat.of k))}
    (f : X ⟶ Y) [LocallyOfFiniteType f.left]
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]
    (y : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ Y) :
    y.left (IsLocalRing.closedPoint K) ∈ Set.range f.left ↔ ∃ x, x ≫ f = y := by
  refine ⟨lift_point f y, ?_⟩
  rintro ⟨x, rfl⟩
  exact ⟨x.left (IsLocalRing.closedPoint K), rfl⟩

private theorem lft_over {S : Scheme.{u}} {X Y : Over S}
    (f : X ⟶ Y) [LocallyOfFiniteType X.hom] : LocallyOfFiniteType f.left := by
  have : LocallyOfFiniteType (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  exact locallyOfFiniteType_of_comp f.left Y.hom

variable (i : B ⟶ G) (b : SchemeAction G (vectorScheme G))

/-- Conjugation of the Lie algebra of a subgroup in the ambient Lie algebra. -/
def conjugation : G.X ⊗ vectorScheme B ⟶ vectorScheme G :=
  b.act (fst G.X (vectorScheme B)) (snd G.X (vectorScheme B) ≫ vectorMap i)

variable (hb : RepresentsAdjoint G b)
    {Q : Over (Spec (CommRingCat.of k))} (q : G.X ⟶ Q)
    (hfib : ∀ (T : Over (Spec (CommRingCat.of k))) (g h : T ⟶ G.X),
      g ≫ q = h ≫ q ↔ g⁻¹ * h ∈ (SubgroupFunctor.range i).carrier T)

private def incidence : G.X ⊗ vectorScheme B ⟶ Q ⊗ vectorScheme G :=
  lift (fst G.X (vectorScheme B) ≫ q) (conjugation i b)

private def translateBack : G.X ⊗ vectorScheme G ⟶ vectorScheme G :=
  b.act (fst G.X (vectorScheme G))⁻¹ (snd G.X (vectorScheme G))

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType B.X.hom] in
include hb hfib in
private theorem incidence_lift_iff {K : Type u} [Field K] [Algebra k K]
    (z : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶
      G.X ⊗ vectorScheme G) :
    (∃ w, w ≫ incidence i b q = z ≫ (q ▷ vectorScheme G)) ↔
      ∃ y, y ≫ vectorMap i = z ≫ translateBack b := by
  let g := z ≫ fst G.X (vectorScheme G)
  let x := z ≫ snd G.X (vectorScheme G)
  have hz : z ≫ translateBack b = b.act g⁻¹ x := by
    rw [translateBack, b.naturality, GrpObj.comp_inv]
  rw [hz]
  constructor
  · rintro ⟨w, hw⟩
    let h := w ≫ fst G.X (vectorScheme B)
    have he : g ≫ q = h ≫ q := by
      have he := congrArg (· ≫ fst Q (vectorScheme G)) hw.symm
      simpa only [incidence, Category.assoc, whiskerRight_fst, lift_fst, g, h] using he
    obtain ⟨u, hu⟩ := SubgroupFunctor.mem_range.mp ((hfib _ g h).mp he)
    obtain ⟨y, hy⟩ := (vectorPoints B K).surjective (w ≫ snd G.X (vectorScheme B))
    have hx : x = b.act h (vectorPoints B K y ≫ vectorMap i) := by
      have hx := congrArg (· ≫ snd Q (vectorScheme G)) hw.symm
      rw [hy]
      simpa only [incidence, Category.assoc, whiskerRight_snd, lift_snd, conjugation,
        b.naturality, h, x] using hx
    refine ⟨vectorPoints B K (adjoint B K u y), ?_⟩
    rw [hx, ← b.act_mul, ← hu, vectorPoints_vectorMap, vectorPoints_vectorMap,
      hb, lieKernelHomLinear_adjoint]
  · rintro ⟨y, hy⟩
    refine ⟨lift g y, ?_⟩
    apply CartesianMonoidalCategory.hom_ext
    · simp only [incidence, Category.assoc, lift_fst, lift_fst_assoc, whiskerRight_fst, g]
    · rw [incidence, Category.assoc, lift_snd, conjugation, b.naturality, lift_fst,
        lift_snd_assoc, hy, ← b.act_mul, mul_inv_cancel, b.act_one,
        Category.assoc, whiskerRight_snd]

include hb hfib in
private theorem incidence_closed [Smooth G.X.hom] [Smooth B.X.hom]
    [Mono i.hom.hom] [Smooth q.left] [Surjective q.left] :
    IsClosed (Set.range (incidence i b q).left) := by
  let Z := vectorScheme G
  have hi := vectorMap_closed i
  have := lft_vector B
  have := lft_tensor G.X (vectorScheme B)
  have := lft_over (incidence i b q)
  have he : (q ▷ Z).left ⁻¹' Set.range (incidence i b q).left =
      (translateBack b).left ⁻¹' Set.range (vectorMap i).left := by
    ext t
    obtain ⟨K, _, _, _, z, rfl⟩ := exists_geometric_point_over (X := G.X ⊗ Z) t
    change (z ≫ (q ▷ Z)).left (IsLocalRing.closedPoint K) ∈ Set.range (incidence i b q).left ↔
      (z ≫ translateBack b).left (IsLocalRing.closedPoint K) ∈ Set.range (vectorMap i).left
    rw [range_iff_lift, range_iff_lift]
    exact incidence_lift_iff i b hb q hfib z
  apply (quotient_tensor q Z).isCoinducing.isClosed_preimage.mp
  rw [he]
  exact (vectorMap i).left.isClosedEmbedding.isClosed_range.preimage (translateBack b).left.continuous

include hb in
/-- The saturation of a parabolic Lie algebra is closed by proper projection
from the incidence correspondence over the flag variety. -/
theorem conjugation_closed [Smooth G.X.hom] (hconn : ConnectedSpace G.X.left)
    (hpar : IsParabolicSubgroup i) :
    IsClosed (Set.range (conjugation i b).left) := by
  have := hpar.smooth
  have : IsClosedImmersion i.hom.hom.left := hpar.isClosedSubgroup
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  obtain ⟨Q, q, hsep, hft, hqc, hsm, hsurj, hqqc, hfib⟩ :=
    smoothSubgroupQuotientExistence k G B i hpar.isClosedSubgroup hpar.smooth
  have := parabolicSubgroupQuotientProper k G hconn B i hpar Q q hsep hft hqc hsm hsurj hqqc hfib
  have hp : IsProper (snd Q (vectorScheme G)).left := by
    change IsProper (pullback.snd Q.hom (vectorScheme G).hom)
    infer_instance
  have he : conjugation i b = incidence i b q ≫ snd Q (vectorScheme G) := by
    rw [incidence, lift_snd]
  rw [he, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp]
  exact (snd Q (vectorScheme G)).left.isClosedMap _ (incidence_closed i b hb q hfib)

omit [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType B.X.hom] in
private theorem vectorPoints_dense {L : Type u} [Field L] [Algebra k L]
    (x : Additive (lieKernel G L)) (hx : Function.Injective (evaluation G L x)) :
    DenseRange (vectorPoints G L x).left := by
  change DenseRange (PrimeSpectrum.comap (evaluation G L x).toRingHom)
  rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
    (RingHom.injective_iff_ker_eq_bot (evaluation G L x).toRingHom).mp hx]
  exact bot_le

omit [LocallyOfFiniteType G.X.hom] in
include hb in
private theorem negativeBorel_surjective (hc : GoodCharacteristic k p.base) :
    Function.Surjective (conjugation p.negativeBorelHom b).left := by
  have := p.isConnectedReductive.smooth
  have hpar := p.isGeometricBorelSubgroup_negativeBorelHom.isParabolicSubgroup
  have := hpar.smooth
  have hclosed := conjugation_closed p.negativeBorelHom b hb
    p.isConnectedReductive.connectedSpace hpar
  obtain ⟨L, _, _, g, ξ, hinj⟩ := Chevalley.dominance p hc
  let y := Additive.ofMul (targetMap p.torusToNegativeBorel L ξ)
  have hy : targetMapLinear p.negativeBorelHom L y = toralVector p ξ := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change (ξ.val ≫ p.torusToNegativeBorel.hom.hom) ≫ p.negativeBorelHom.hom.hom =
      ξ.val ≫ p.inclusion.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, p.torusToNegativeBorel_comp]
  have hd := vectorPoints_dense _ hinj
  have he : vectorPoints G L (adjoint G L g (toralVector p ξ)) =
      lift g (vectorPoints p.negativeBorel L y) ≫ conjugation p.negativeBorelHom b := by
    rw [conjugation, b.naturality, lift_fst, lift_snd_assoc, vectorPoints_vectorMap, hy, hb]
  rw [he, Over.comp_left, Scheme.Hom.comp_base, TopCat.coe_comp] at hd
  intro x
  exact closure_minimal (Set.range_comp_subset_range _ _) hclosed (hd x)

omit [LocallyOfFiniteType B.X.hom] in
include hb in
private theorem exists_conjugate [Smooth B.X.hom]
    (hs : Function.Surjective (conjugation i b).left)
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] (x : Additive (lieKernel G K)) :
    ∃ g : AffinePoints G K, adjoint G K g x ∈ LinearMap.range (targetMapLinear i K) := by
  have := lft_vector B
  have := lft_tensor G.X (vectorScheme B)
  have := lft_over (conjugation i b)
  obtain ⟨z, hz⟩ := lift_point (conjugation i b) (vectorPoints G K x) (hs _)
  let g := z ≫ fst G.X (vectorScheme B)
  obtain ⟨y, hy⟩ := (vectorPoints B K).surjective (z ≫ snd G.X (vectorScheme B))
  refine ⟨g⁻¹, y, ?_⟩
  apply (vectorPoints G K).injective
  rw [← hb, ← hz, conjugation, b.naturality, ← Category.assoc z (snd _ _), ← hy,
    vectorPoints_vectorMap, ← b.act_mul]
  change _ = b.act (g⁻¹ * g) _
  rw [inv_mul_cancel, b.act_one]

end BorelCoverage

open BorelCoverage in
/-- Over an algebraically closed extension, every Lie algebra element has
an adjoint translate in the scalar extension of the nonpositive grades. -/
theorem exists_adjoint_mem_nonpos (hc : GoodCharacteristic k p.base)
    (b : SchemeAction G (Lie.vectorScheme G)) (hb : Lie.RepresentsAdjoint G b)
    {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] (x : Additive (lieKernel G K)) :
    ∃ g : Lie.AffinePoints G K, adjoint G K g x ∈
      Submodule.span K (lieKernelMapLinear G (Algebra.ofId k K) ''
        (↑(⨆ n : ℕ, principalGrade p (-(n : ℤ))) : Set _)) := by
  have := p.isConnectedReductive.smooth
  have := p.isGeometricBorelSubgroup_negativeBorelHom.1.smooth
  obtain ⟨g, hg⟩ := exists_conjugate p.negativeBorelHom b hb
    (negativeBorel_surjective p b hb hc) x
  refine ⟨g, Lie.range_targetMapLinear_le_span K p.negativeBorelHom _ ?_ hg⟩
  rw [← negativeBorelLie_eq_iSup, SubgroupFunctor.lie_eq_range _ _ p.negativeBorelHom
    ⟨p.isRepresentedBy_negativeBorelHom.1, rfl⟩]

end Langlands.Ngo
