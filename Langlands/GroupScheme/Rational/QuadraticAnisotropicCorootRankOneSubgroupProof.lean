import Langlands.GroupScheme.Rational.QuadraticAnisotropicCorootRankOneSubgroup
import Langlands.GroupScheme.Rational.QuadraticAnisotropicRootCentralizer
import Langlands.GroupScheme.Reductive.AbsolutelyAlmostSimpleIrreducibleProof
import Langlands.GroupScheme.Reductive.RootDatumRationalBase
import Langlands.GroupScheme.Reductive.TitsIndexExistenceProof
import Langlands.GroupScheme.Reductive.TitsIndexFieldExtensionCartan
import Langlands.GroupScheme.SimplyConnected.LocalRankOneTitsIndexNormalization
import Langlands.GroupScheme.Torus.RootSupportBaseChange

/-! # Rank-one subgroups through coroots of anisotropic quadratic tori -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.RationalSpan

namespace Langlands.GroupScheme

open QuadraticAnisotropicToralKernel

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

private theorem relativeRootSpan_finrank_eq_one_of_roots_eq_pair
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (hT : IsSplitTorus T.toGrp) (i : T.toGrp ⟶ G) (α : characterLattice T)
    (hroots : roots i = {α, -α}) :
    Module.finrank ℚ (relativeRootSpan i) = 1 := by
  have hα : α ∈ roots i := by rw [hroots]; simp
  have hα0 : α ≠ 0 := (mem_roots.mp hα).1
  have hz : toRat α ≠ 0 := by
    rw [← toRat.map_zero]
    exact fun h => hα0 (hT.character_toRat_injective h)
  have hneg : -toRat α ∈ Submodule.span ℚ {toRat α} :=
    neg_mem (Submodule.subset_span (Set.mem_singleton _))
  rw [relativeRootSpan, ratSpan, relativeRoots_eq_roots, hroots, Set.image_insert_eq,
    Set.image_singleton, map_neg, Set.pair_comm, Submodule.span_insert_eq_span hneg]
  exact finrank_span_singleton hz

private theorem isAbsolutelyAlmostSimple_of_split_root_pair
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (hG : IsSemisimple G)
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) (hT : IsSplitTorus T.toGrp)
    (α : characterLattice T) (hroots : roots i = {α, -α}) :
    IsAbsolutelyAlmostSimple G := by
  let : Smooth G.X.hom := hG.isConnectedReductive.smooth
  let : LocallyOfFiniteType G.X.hom := inferInstance
  let K := AlgebraicClosure k
  let b := algebraBaseMap k K
  let G_K := (GroupScheme.baseChange b).obj G
  let T_K := (CommGroupScheme.baseChange b).obj T
  let i_K : T_K.toGrp ⟶ G_K := (GroupScheme.baseChange b).map i
  let : IsAffineHom G_K.X.hom := inferInstanceAs (IsAffineHom (Limits.pullback.snd G.X.hom b))
  let : LocallyOfFiniteType G_K.X.hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.snd G.X.hom b))
  have hGK : IsSemisimple G_K := hG.baseChange_toAlgebraicClosure
  have hiK : IsMaximalTorus i_K := (maximalTorusBaseChange k K G T i hi.1 hi.2.1).mp hi
  have hTK : IsSplitTorus T_K.toGrp := hT.baseChange b
  let α_K := characterLattice.baseChange b T α
  have hrootsK : roots i_K = {α_K, -α_K} := by
    rw [roots_baseChange (K := K) G T hT i, hroots, Set.image_insert_eq, Set.image_singleton,
      map_neg]
  have hrank := relativeRootSpan_finrank_eq_one_of_roots_eq_pair hTK i_K α_K hrootsK
  let : Nontrivial (relativeRootSpan i_K) := Module.nontrivial_of_finrank_eq_succ hrank
  let : IsSimpleOrder (Submodule ℚ (relativeRootSpan i_K)) :=
    is_simple_module_of_finrank_eq_one (K := ℚ) (A := ℚ) hrank
  let : Mono i_K.hom.hom.left := hiK.2.1.mono
  obtain ⟨J, _, P, hP, _⟩ :=
    rootDatumExistenceIndependent K G_K hGK.isConnectedReductive T_K hTK i_K hiK
  let hfinite := hTK.finite_relativeRoots i_K
  let Q := hP.relativeRootReflectionData.rootPairing hTK hfinite
  have hirr : Q.IsIrreducible :=
    RootPairing.IsIrreducible.mk' Q fun U _ hU => (eq_bot_or_eq_top U).resolve_left hU
  have hsimple := isAlmostSimple_of_isIrreducible hGK i_K ⟨hTK, hiK.2.1⟩ hiK Q
    (hP.relativeRootReflectionData.rootPairing_root_image hTK hfinite) hirr
  exact ⟨IsAlmostSimple.of_fieldExtension (K := K) hsimple, hsimple⟩

private theorem nonempty_equiv_fin_one_of_rootDatum_roots_eq_pair
    {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {J : Type u} {P : RootDatum J (characterLattice T) (cocharacterLattice T)}
    (base : P.Base) (α : characterLattice T) (hroots : Set.range P.root = {α, -α}) :
    Nonempty (base.support ≃ Fin 1) := by
  have hJ : Nonempty J := by
    have hα : α ∈ Set.range P.root := by rw [hroots]; simp
    obtain ⟨a, _⟩ := hα
    exact ⟨a⟩
  have hmem (a : J) : P.root a = α ∨ P.root a = -α := by
    have hr : P.root a ∈ Set.range P.root := Set.mem_range_self a
    simpa only [hroots, Set.mem_insert_iff, Set.mem_singleton_iff] using hr
  obtain ⟨a, ha⟩ := base.support_nonempty
  have hsub : Subsingleton base.support := by
    refine ⟨fun r s => Subtype.ext ?_⟩
    by_contra hrs
    have hlin : LinearIndepOn ℤ P.root {(r : J), (s : J)} := by
      apply base.linearIndepOn_root.mono
      intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact r.property
      · exact s.property
    have hsum : P.root (r : J) + P.root (s : J) = 0 := by
      rcases hmem r with hr | hr <;> rcases hmem s with hs | hs
      · exact (hrs (P.root.injective (hr.trans hs.symm))).elim
      · rw [hr, hs, add_neg_cancel]
      · rw [hr, hs, neg_add_cancel]
      · exact (hrs (P.root.injective (hr.trans hs.symm))).elim
    exact one_ne_zero (((LinearIndepOn.pair_iff P.root hrs).mp hlin 1 1
      (by simpa only [one_smul] using hsum)).1)
  let : Unique base.support := ⟨⟨⟨a, ha⟩⟩, fun _ => Subsingleton.elim _ _⟩
  exact ⟨Equiv.ofUnique _ _⟩

private theorem hasInnerTypeA_one_of_split_root_pair
    {k L : Type u} [Field k] [Field L] [Algebra k L] [Algebra.IsSeparable k L]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : TitsIndexData G)
    {T : CommGroupScheme (Spec (CommRingCat.of L))}
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k L)).obj G).X.hom]
    (i : T.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
    (hi : IsMaximalTorus i) (hT : IsSplitTorus T.toGrp)
    (α : characterLattice T) (hroots : roots i = {α, -α}) :
    d.HasInnerTypeA 1 := by
  let φ : L →ₐ[k] SeparableClosure k := IsSepClosed.lift
  let : Algebra L (SeparableClosure k) := φ.toRingHom.toAlgebra
  let : IsScalarTower k L (SeparableClosure k) :=
    IsScalarTower.of_algebraMap_eq' φ.comp_algebraMap.symm
  let G_L := (GroupScheme.baseChange (algebraBaseMap k L)).obj G
  have hGL := connectedReductiveFieldExtensionStatement k L G d.isSemisimple.isConnectedReductive
  obtain ⟨J, _, P, hP, _⟩ := rootDatumExistenceIndependent L G_L hGL T hT i hi
  let base := d.splitMaximalTorusBase hT hi hP
  obtain ⟨e⟩ := nonempty_equiv_fin_one_of_rootDatum_roots_eq_pair base α (hP.2.1.trans hroots)
  let number := (d.splitMaximalTorusBaseEquiv hT hi hP).trans e
  refine ⟨by decide, ⟨number, ?_⟩, d.starIsTrivial_of_equiv_fin_one number⟩
  intro a c
  have h : c = a := number.injective (Subsingleton.elim _ _)
  subst c
  simp [TitsIndexData.cartan, RootPairing.pairing_same, CartanMatrix.A]

/-- A coroot component of a quadratic anisotropic maximal torus factors through
the simply connected derived group of the descended root centralizer. -/
theorem quadraticAnisotropicCorootRankOneSubgroup :
    QuadraticAnisotropicCorootRankOneSubgroupStatement.{u} := by
  intro F _ G _ _ hG L _ _ _ _ hL T i hi hTL hTa J P hP j χ π hπ
  let b := algebraBaseMap F L
  let B := GroupScheme.baseChange b
  obtain ⟨M, m, D, d, hm, hd, hD, hML, t, ht, htmax, hroots⟩ :=
    exists_rootCentralizer_derived i hG hL hi hTL hTa hP j
  have hclosed : IsClosedSubgroup (d ≫ m) := hd.1.comp hm
  let : IsAffineHom D.X.hom := hclosed.isAffineHom_source
  let : LocallyOfFiniteType D.X.hom := hclosed.locallyOfFiniteType
  let : IsAffineHom M.X.hom := hm.isAffineHom_source
  let : LocallyOfFiniteType M.X.hom := hm.locallyOfFiniteType
  have hdL : IsDerivedSubgroup (B.map d) :=
    hd.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b M)
  obtain ⟨U, s, β, hs, hU, hpair⟩ :=
    exists_splitMaximalTorus_roots_eq_pair_derived hML (B.map d) hdL t htmax hTL _ hroots
  let : IsAffineHom (B.obj D).X.hom := (hdL.isConnectedReductive hML).isAffineHom
  have hDL : IsSimplyConnected (B.obj D) := isSimplyConnectedFieldExtension F L D hD
  have hsimple := isAbsolutelyAlmostSimple_of_split_root_pair hDL.isSemisimple s hs hU β hpair
  let : IsAffineHom (B.obj M).X.hom := hML.isAffineHom
  have hj : P.root j ∈ roots t := by rw [hroots]; simp
  obtain ⟨f, hf⟩ :=
    exists_factor_coroot_component i hi hG hTL hP j χ π hπ m d hm hd hML t ht htmax hj
  obtain ⟨index⟩ := titsIndexExistence F D hD.isSemisimple
  exact ⟨D, inferInstance, inferInstance, d ≫ m, f, hclosed, hf, hD,
    IsAbsolutelyAlmostSimple.of_fieldExtension (K := L) hsimple,
    index, hasInnerTypeA_one_of_split_root_pair index s hs hU β hpair⟩

end Langlands.GroupScheme
