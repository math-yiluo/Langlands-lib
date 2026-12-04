import Langlands.GroupScheme.SimplyConnected.FactorComponentEmbedding
import Langlands.GroupScheme.SplitExistence.PinnedChevalleyRootCoordinates
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.Rational.RootParametrizationScalars
import Langlands.GroupScheme.Reductive.ProductTorusRootSubgroup
import Langlands.GroupScheme.Rational.RootSubgroupConjugation
import Langlands.GroupScheme.Rational.RelativeRootGroupAbsoluteGenerationProof
import Langlands.GroupScheme.SimplyConnected.SplitNecessity
import Mathlib.LinearAlgebra.RootSystem.Finite.Nondegenerate

/-!
# Root subgroups of a simply connected group and of its almost-simple factors

Let `G` be a group scheme over a field with a decomposition `D` as a product of simply connected
almost-simple factors, and let `F` be a maximal torus of the factor `i` compatible with a split
maximal torus `t` of `G`. This module compares root subgroups, points normalizing the torus and
coroots of `G` with those of the factor.

* `projection_mem_subgroup` and `inclusion_mem_subgroup`: the projection to the factor carries
  the root subgroup of `G` for a character pulled back from the factor torus into the root
  subgroup of the factor, and the inclusion of the factor carries it back.
* `projection_mem_normalizerPoints`: the projection carries rational points normalizing the
  ambient torus to points normalizing the factor torus.
* `factorRootParametrization`, `projection_rationalPoint`, `exists_projection_rationalPoint`:
  for a split pinning of `G`, an ambient root map of a root of the factor, followed by the
  projection, is a root map of the induced pinning of the factor. Hence the projection of the
  rational point with coordinate `c` is the rational point of any root map of the factor with
  coordinate `c * e`, for a nonzero `e` independent of `c`.
* `coroot_comp_torusHom`: for simply connected `G`, the coroot of a root of the factor, carried
  to the ambient torus, is the ambient coroot of the same root.
* `projection_rationalPoint_eq_one`: the projection to a factor kills the rational points of the
  root subgroups of the other factors.
-/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.SimplyConnectedAlmostSimpleProduct.FactorMaximalTorus

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {D : SimplyConnectedAlmostSimpleProduct G}
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {t : T.toGrp ⟶ G}
  {i : D.Index} (F : D.FactorMaximalTorus t i)

omit [IsAffineHom G.X.hom] in
/-- The factor torus maps to the factor through the ambient torus and the projection. -/
theorem torusHom_comp_projection :
    CommGroupScheme.groupHom F.torusHom ≫ t ≫ D.projection i = F.subgroupHom := by
  rw [← F.projection_comp, ← Category.assoc, F.projection_section, Category.id_comp]

omit [IsAffineHom G.X.hom] in
/-- The projection of a point of an ambient root subgroup lies in the root subgroup of the
factor for the restricted character. -/
theorem projection_mem_subgroup {α : characterLattice T} {β : characterLattice F.torus}
    (hαβ : α = F.projectionHom ≫ β) {W : Over (Spec (CommRingCat.of k))} {g : W ⟶ G.X}
    (hg : g ∈ (RelativeRoot.subgroup t α).carrier W) :
    g ≫ (D.projection i).hom.hom ∈ (RelativeRoot.subgroup F.subgroupHom β).carrier W := by
  have h1 := RelativeRoot.comp_mem_subgroup t α (D.projection i) hg
  have h2 := RelativeRoot.subgroup_le_subgroup_comp_torusHom F.torusHom (t ≫ D.projection i) α
    W h1
  have hβ : F.torusHom ≫ α = β := by
    rw [hαβ, ← Category.assoc, F.torusHom_projectionHom, Category.id_comp]
  rwa [torusHom_comp_projection, hβ] at h2

omit [IsAffineHom G.X.hom] in
/-- The complement of the factor in the ambient torus projects trivially to the factor. -/
theorem complement_projectionHom :
    (𝟙 T - F.projectionHom ≫ F.torusHom) ≫ F.projectionHom = 0 := by
  rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, F.torusHom_projectionHom,
    Category.comp_id, sub_self]

omit [IsAffineHom G.X.hom] in
/-- The inclusion of a point of a root subgroup of the factor, for the factor torus, lies in the
root subgroup of the ambient group for the pulled-back character. -/
theorem inclusion_mem_subgroup {β : characterLattice F.torus}
    {W : Over (Spec (CommRingCat.of k))} {g : W ⟶ (D.factor i).X}
    (hg : g ∈ (RelativeRoot.subgroup F.subgroupHom β).carrier W) :
    g ≫ (D.inclusion i).hom.hom ∈
      (RelativeRoot.subgroup t (F.projectionHom ≫ β)).carrier W := by
  have h1 := RelativeRoot.comp_mem_subgroup F.subgroupHom β (D.inclusion i) hg
  rw [← F.comp_eq] at h1
  refine RelativeRoot.mem_subgroup_of_decomposition t F.torusHom F.projectionHom
    (𝟙 T - F.projectionHom ≫ F.torusHom) (𝟙 T) (by rw [Category.id_comp, add_sub_cancel]) β h1 ?_
  rw [mem_conjugation_fixedSubgroup_iff]
  intro V b h
  apply Commute.symm
  rw [← Category.assoc, D.commute_inclusion_iff]
  have hz : (h ≫ (CommGroupScheme.groupHom (𝟙 T - F.projectionHom ≫ F.torusHom) ≫ t).hom.hom) ≫
      (D.projection i).hom.hom = 1 := by
    have hp : t ≫ D.projection i = CommGroupScheme.groupHom F.projectionHom ≫ F.subgroupHom :=
      F.projection_comp.symm
    have hq := congrArg (fun f => h ≫ (CommGroupScheme.groupHom
      (𝟙 T - F.projectionHom ≫ F.torusHom)).hom.hom ≫ f.hom.hom) hp
    simp only [Grp.comp_hom_hom] at hq
    simp only [Grp.comp_hom_hom, Category.assoc, hq]
    rw [← Category.assoc h, ← Category.assoc, ← comp_groupHom_comp, complement_projectionHom,
      comp_groupHom_zero, MonObj.one_comp]
  rw [hz]
  exact Commute.one_right _

section Normalizer

/-- The endomorphism of the factor torus obtained from an automorphism `σ` of the ambient torus
by restricting along the inclusion of the factor torus and projecting back to it. -/
def normalizerEnd (σ : T ≅ T) : F.torus.toGrp ⟶ F.torus.toGrp :=
  CommGroupScheme.groupHom F.torusHom ≫ CommGroupScheme.groupHom σ.hom ≫ F.projection

omit [IsAffineHom G.X.hom] in
/-- Conjugation by the projection of a point normalizing the ambient torus through `σ`
restricts on the factor torus to the endomorphism induced by `σ`. -/
theorem subgroupHom_comp_innerIso {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X}
    {σ : T ≅ T} (hn : IsNormalizingPoint t n σ) :
    F.subgroupHom ≫ ((D.factor i).innerIso (n ≫ (D.projection i).hom.hom)).hom =
      F.normalizerEnd σ ≫ F.subgroupHom := by
  calc F.subgroupHom ≫ ((D.factor i).innerIso (n ≫ (D.projection i).hom.hom)).hom
      = (CommGroupScheme.groupHom F.torusHom ≫ t ≫ D.projection i) ≫
          ((D.factor i).innerIso (n ≫ (D.projection i).hom.hom)).hom := by
        rw [torusHom_comp_projection]
    _ = CommGroupScheme.groupHom F.torusHom ≫ (t ≫ (G.innerIso n).hom) ≫ D.projection i := by
        rw [Category.assoc, Category.assoc, ← innerIso_hom_comp, Category.assoc]
    _ = CommGroupScheme.groupHom F.torusHom ≫ CommGroupScheme.groupHom σ.hom ≫
          t ≫ D.projection i := by
        rw [hn, Category.assoc]
    _ = F.normalizerEnd σ ≫ F.subgroupHom := by
        rw [← F.projection_comp]
        simp only [normalizerEnd, Category.assoc]

omit [IsAffineHom G.X.hom] in
/-- The endomorphisms of the factor torus induced by `σ` and by its inverse are inverse to each
other, when `σ` comes from a point normalizing the ambient torus. -/
theorem normalizerEnd_comp_normalizerEnd [Mono F.subgroupHom.hom.hom.left]
    {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X}
    {σ : T ≅ T} (hn : IsNormalizingPoint t n σ) :
    F.normalizerEnd σ ≫ F.normalizerEnd σ.symm = 𝟙 _ := by
  have : Mono F.subgroupHom.hom.hom := Over.mono_of_mono_left _
  apply (show (SubgroupFunctor.range F.subgroupHom).IsRepresentedBy F.subgroupHom from
    ⟨inferInstance, rfl⟩).hom_ext
  rw [Category.assoc, ← F.subgroupHom_comp_innerIso hn.inv, ← Category.assoc,
    ← F.subgroupHom_comp_innerIso hn, Category.assoc, Category.id_comp]
  rw [GrpObj.inv_comp, innerIso_inv_hom, Iso.hom_inv_id, Category.comp_id]

/-- The automorphism of the factor torus induced by a point normalizing the ambient torus. -/
def normalizerAut [Mono F.subgroupHom.hom.hom.left]
    {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X}
    {σ : T ≅ T} (hn : IsNormalizingPoint t n σ) : F.torus ≅ F.torus where
  hom := Additive.ofMul (F.normalizerEnd σ)
  inv := Additive.ofMul (F.normalizerEnd σ.symm)
  hom_inv_id := congrArg Additive.ofMul (F.normalizerEnd_comp_normalizerEnd hn)
  inv_hom_id := by
    have h := F.normalizerEnd_comp_normalizerEnd hn.inv
    rw [Iso.symm_symm_eq] at h
    exact congrArg Additive.ofMul h

omit [IsAffineHom G.X.hom] in
/-- The projection to a factor carries points normalizing the ambient torus to points
normalizing the factor torus. -/
theorem projection_mem_normalizerPoints [Mono F.subgroupHom.hom.hom.left]
    {n : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X} (hn : n ∈ normalizerPoints t) :
    rationalPoints.map (D.projection i) n ∈ normalizerPoints F.subgroupHom := by
  obtain ⟨σ, hσ⟩ := hn
  exact ⟨F.normalizerAut hσ, F.subgroupHom_comp_innerIso hσ⟩

end Normalizer

section Parametrization

variable (D) (hG : IsSemisimple G) (p : SplitPinning G) {i : D.Index}
  (F : D.FactorMaximalTorus p.inclusion i)
  {K : Type u} {Q : RootDatum K (characterLattice F.torus) (cocharacterLattice F.torus)}
  (hQ : IsRootDatumOf F.subgroupHom Q)

local notation "idx" =>
  F.rootIndex D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hQ

/-- The ambient root subgroup of a factor root lies in the factor. -/
theorem root_subgroup_le_range_inclusion (b : K) :
    RelativeRoot.subgroup p.inclusion (p.rootDatum.root (idx b)) ≤
      SubgroupFunctor.range (D.inclusion i) :=
  (D.rootFactorIndex_eq_iff hG p.isSplitTorus p.inclusion p.isMaximalTorus _ i).mp
    (F.rootIndex_factor D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hQ b)

omit [IsAffineHom G.X.hom] in
/-- The inclusion of a factor represents its own range. -/
theorem inclusion_isRepresentedBy [IsAffineHom G.X.hom] :
    (SubgroupFunctor.range (D.inclusion i)).IsRepresentedBy (D.inclusion i) := by
  have : IsClosedImmersion (D.inclusion i).hom.hom.left := D.isClosedSubgroup_inclusion i
  exact ⟨Over.mono_of_mono_left _, rfl⟩

/-- An ambient root map of a factor root, factored through the inclusion of the factor. -/
def factorRootHom {b : K} (x : p.RootParametrization (idx b)) :
    VectorGroup.groupScheme (CommRingCat.of k) 1 ⟶ D.factor i :=
  SubgroupFunctor.IsRepresentedBy.factorHom (inclusion_isRepresentedBy D) x.hom
    (by rw [x.represents.2]; exact F.root_subgroup_le_range_inclusion D hG p hQ b)

/-- The factored root map followed by the inclusion of the factor is the ambient root map. -/
theorem factorRootHom_comp {b : K} (x : p.RootParametrization (idx b)) :
    F.factorRootHom D hG p hQ x ≫ D.inclusion i = x.hom :=
  SubgroupFunctor.IsRepresentedBy.factorHom_comp _ _ _

/-- The factored root map is the ambient root map followed by the projection to the factor. -/
theorem factorRootHom_eq {b : K} (x : p.RootParametrization (idx b)) :
    F.factorRootHom D hG p hQ x = x.hom ≫ D.projection i := by
  rw [← F.factorRootHom_comp D hG p hQ x, Category.assoc, D.inclusion_projection,
    Category.comp_id]

variable [Finite K] [Q.IsReduced]

/-- The ambient root map of a factor root, followed by the projection to the factor, is a root
map of the induced pinning of the factor. -/
def factorRootParametrization {b : K} (x : p.RootParametrization (idx b)) :
    (F.inducedPinning D hG p hQ).RootParametrization b where
  hom := F.factorRootHom D hG p hQ x
  represents := by
    have hinc := inclusion_isRepresentedBy (i := i) D
    have hm : Mono (F.factorRootHom D hG p hQ x ≫ D.inclusion i).hom.hom := by
      rw [F.factorRootHom_comp]; exact x.represents.1
    refine ⟨?_, ?_⟩
    · rw [Grp.comp_hom_hom] at hm
      have := hm
      exact mono_of_mono _ (D.inclusion i).hom.hom
    · have hα := F.rootIndex_root D hG p.isSplitTorus p.inclusion p.isMaximalTorus
        p.isRootDatum hQ b
      apply le_antisymm
      · rintro W g ⟨v, rfl⟩
        change v ≫ (F.factorRootHom D hG p hQ x).hom.hom ∈
          (RelativeRoot.subgroup F.subgroupHom (Q.root b)).carrier W
        rw [F.factorRootHom_eq, Grp.comp_hom_hom, ← Category.assoc]
        apply F.projection_mem_subgroup hα
        rw [← x.represents.2]
        exact ⟨v, rfl⟩
      · intro W g hg
        have h1 := F.inclusion_mem_subgroup hg
        rw [show (F.inducedPinning D hG p hQ).rootDatum.root b = Q.root b from rfl, ← hα,
          ← x.represents.2] at h1
        obtain ⟨v, hv⟩ := SubgroupFunctor.mem_range.mp h1
        refine ⟨v, ?_⟩
        apply hinc.1.right_cancellation
        change (v ≫ (F.factorRootHom D hG p hQ x).hom.hom) ≫ (D.inclusion i).hom.hom = _
        rw [Category.assoc, ← Grp.comp_hom_hom, F.factorRootHom_comp]
        exact hv
  isClosedSubgroup := by
    have : IsClosedImmersion (D.inclusion i).hom.hom.left := D.isClosedSubgroup_inclusion i
    have h : IsClosedImmersion ((F.factorRootHom D hG p hQ x).hom.hom.left ≫
        (D.inclusion i).hom.hom.left) := by
      rw [← Over.comp_left, ← Grp.comp_hom_hom, F.factorRootHom_comp]
      exact x.isClosedSubgroup
    exact IsClosedImmersion.of_comp_isClosedImmersion _ (D.inclusion i).hom.hom.left
  torus_equivariant := by
    intro W s c
    have hinc := inclusion_isRepresentedBy (i := i) D
    apply hinc.1.right_cancellation
    have hr : F.torusHom ≫ p.rootDatum.root (idx b) = Q.root b :=
      F.rootIndex_restrict D hG p hQ b
    have hx := x.torus_equivariant W (s ≫ (CommGroupScheme.groupHom F.torusHom).hom.hom) c
    have hcv : VectorGroup.charValue (p.rootDatum.root (idx b)) W
        (s ≫ (CommGroupScheme.groupHom F.torusHom).hom.hom) =
        VectorGroup.charValue (Q.root b) W s := by
      rw [← hr]
      simp only [VectorGroup.charValue, comp_groupHom_comp]
      rfl
    have hs : (s ≫ (CommGroupScheme.groupHom F.torusHom).hom.hom) ≫ p.inclusion.hom.hom =
        (s ≫ F.subgroupHom.hom.hom) ≫ (D.inclusion i).hom.hom := by
      have h := congrArg (fun f => s ≫ f.hom.hom) F.comp_eq
      simpa only [Grp.comp_hom_hom, Category.assoc] using h
    have hxx : x.hom.hom.hom = (F.factorRootHom D hG p hQ x).hom.hom ≫
        (D.inclusion i).hom.hom := by
      rw [← Grp.comp_hom_hom, F.factorRootHom_comp]
    change ((s ≫ F.subgroupHom.hom.hom) * (VectorGroup.scalarPoint (CommRingCat.of k) W c ≫
        (F.factorRootHom D hG p hQ x).hom.hom) * (s ≫ F.subgroupHom.hom.hom)⁻¹) ≫
        (D.inclusion i).hom.hom =
      (VectorGroup.scalarPoint (CommRingCat.of k) W (VectorGroup.charValue (Q.root b) W s * c) ≫
        (F.factorRootHom D hG p hQ x).hom.hom) ≫ (D.inclusion i).hom.hom
    rw [MonObj.mul_comp, MonObj.mul_comp, GrpObj.inv_comp, ← hs,
      Category.assoc (VectorGroup.scalarPoint (CommRingCat.of k) W c), ← hxx, hx, hcv,
      Category.assoc, ← hxx]

/-- The projection to the factor of a rational point of an ambient root map of a factor root is
the rational point of the induced root map of the factor with the same coordinate. -/
theorem projection_rationalPoint {b : K} (x : p.RootParametrization (idx b)) (c : k) :
    rationalPoints.map (D.projection i) (x.rationalPoint c) =
      (F.factorRootParametrization D hG p hQ x).rationalPoint c := by
  change (VectorGroup.scalarPoint (CommRingCat.of k) _ _ ≫ x.hom.hom.hom) ≫
      (D.projection i).hom.hom =
    VectorGroup.scalarPoint (CommRingCat.of k) _ _ ≫ (F.factorRootHom D hG p hQ x).hom.hom
  rw [F.factorRootHom_eq, Grp.comp_hom_hom, Category.assoc]

/-- The projection to the factor of a rational point of an ambient root map of a factor root is
a rational point of any root map of the factor, with the coordinate scaled by a nonzero field
element independent of the coordinate. -/
theorem exists_projection_rationalPoint {b : K} (x : p.RootParametrization (idx b))
    (y : (F.inducedPinning D hG p hQ).RootParametrization b) :
    ∃ e : k, e ≠ 0 ∧ ∀ c : k,
      rationalPoints.map (D.projection i) (x.rationalPoint c) = y.rationalPoint (c * e) :=
  ⟨_, SplitPinning.RootParametrization.comparisonScalar_ne_zero _ y, fun c => by
    rw [F.projection_rationalPoint D hG p hQ x c,
      SplitPinning.RootParametrization.rationalPoint_eq_comparisonScalar]⟩

end Parametrization

section Coroot

variable (D) (hG : IsSemisimple G) (p : SplitPinning G) {i : D.Index}
  (F : D.FactorMaximalTorus p.inclusion i)
  {K : Type u} {Q : RootDatum K (characterLattice F.torus) (cocharacterLattice F.torus)}
  (hQ : IsRootDatumOf F.subgroupHom Q)

local notation "idx" =>
  F.rootIndex D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hQ

/-- Every ambient root pairs with the coroot of a factor root, carried to the ambient torus,
as with the ambient coroot of the same root. -/
theorem pairing_coroot_comp_torusHom (b : K) (β : p.rootIndex) :
    latticePairing p.torus (p.rootDatum.root β) (Q.coroot b ≫ F.torusHom) =
      p.rootDatum.pairing β (idx b) := by
  change gmEndEquiv k ((Q.coroot b ≫ F.torusHom) ≫ p.rootDatum.root β) = _
  rw [Category.assoc]
  by_cases hβ : D.rootDatumFactorIndex hG p.isSplitTorus p.inclusion p.isMaximalTorus
      p.isRootDatum β = i
  · obtain ⟨c, rfl⟩ := F.rootIndex_surjective D hG p.isSplitTorus p.inclusion p.isMaximalTorus
      p.isRootDatum hQ hβ
    rw [F.rootIndex_restrict D hG p hQ c,
      F.pairing_rootIndex D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hQ,
      ← Q.root_coroot_eq_pairing, hQ.1]
    rfl
  · have hroot : p.rootDatum.root β ∈ roots p.inclusion := by
      rw [← p.isRootDatum.2.1]
      exact Set.mem_range_self β
    rw [F.root_restrict_eq_zero_of_other hG p.isSplitTorus p.isMaximalTorus hroot hβ,
      Limits.comp_zero, (gmEndEquiv k).map_zero, eq_comm]
    apply D.pairing_eq_zero_of_rootDatumFactorIndex_ne hG p.isSplitTorus p.inclusion
      p.isMaximalTorus p.isRootDatum
    rwa [F.rootIndex_factor D hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum hQ]

/-- For a simply connected group, the coroot of a factor root, carried to the ambient torus,
is the ambient coroot of the same root. -/
theorem coroot_comp_torusHom (hsc : IsSimplyConnected G) (b : K) :
    Q.coroot b ≫ F.torusHom = p.rootDatum.coroot (idx b) := by
  classical
  have : Fintype p.rootIndex := Fintype.ofFinite _
  let m : cocharacterLattice p.torus := Q.coroot b ≫ F.torusHom - p.rootDatum.coroot (idx b)
  have hpair (β : p.rootIndex) : p.rootDatum.toLinearMap (p.rootDatum.root β) m = 0 := by
    rw [map_sub, p.isRootDatum.1, F.pairing_coroot_comp_torusHom D hG p hQ b β,
      ← p.isRootDatum.1, RootPairing.root_coroot_eq_pairing, sub_self]
  have hspan : p.rootDatum.corootSpan ℤ = ⊤ :=
    splitSimplyConnectedCorootSpan k G hsc p.torus p.isSplitTorus p.inclusion p.isMaximalTorus
      p.rootIndex p.rootDatum p.isRootDatum p.isReduced
  have hker : m ∈ LinearMap.ker p.rootDatum.CorootForm := by
    rw [LinearMap.mem_ker]
    ext ν
    rw [RootPairing.corootForm_apply_apply]
    simp [hpair]
  have h0 := Submodule.disjoint_def.mp p.rootDatum.disjoint_corootSpan_ker_corootForm m
    (hspan ▸ Submodule.mem_top) hker
  exact sub_eq_zero.mp h0

end Coroot

end Langlands.GroupScheme.SimplyConnectedAlmostSimpleProduct.FactorMaximalTorus

namespace Langlands.GroupScheme.SimplyConnectedAlmostSimpleProduct

variable {k : Type u} [Field k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  (D : SimplyConnectedAlmostSimpleProduct G) (hG : IsSemisimple G) (p : SplitPinning G)

/-- The projection to a factor kills the rational points of every root subgroup carried by a
different factor. -/
theorem projection_rationalPoint_eq_one {a : p.rootIndex} {i : D.Index}
    (ha : D.rootDatumFactorIndex hG p.isSplitTorus p.inclusion p.isMaximalTorus p.isRootDatum a ≠
      i)
    (x : p.RootParametrization a) (c : k) :
    rationalPoints.map (D.projection i) (x.rationalPoint c) = 1 := by
  have hmem : x.rationalPoint c ∈
      (RelativeRoot.subgroup p.inclusion (p.rootDatum.root a)).carrier _ :=
    (x.mem_rootSubgroup_iff _ _).mpr ⟨_, rfl⟩
  obtain ⟨z, hz⟩ := SubgroupFunctor.mem_range.mp
    (D.root_subgroup_le_rootFactorIndex hG p.isSplitTorus p.inclusion p.isMaximalTorus _ _ hmem)
  rw [rationalPoints.map_apply, ← hz]
  exact D.inclusion_projection_points_ne _ i ha z

end Langlands.GroupScheme.SimplyConnectedAlmostSimpleProduct
