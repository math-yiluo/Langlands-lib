import Langlands.GroupScheme.Rational.TorusCentralizerMaximalSplit
import Langlands.GroupScheme.Rational.TypeD5ClosedSubgroupRank
import Langlands.GroupScheme.Rational.SplitRankMaximality
import Langlands.GroupScheme.Rational.AnisotropicTorusCompactness
import Langlands.GroupScheme.Torus.WeilRestrictionNormOne
import Langlands.GroupScheme.Torus.FiniteImage
import Langlands.GroupScheme.UnitSubgroup

/-! # The centralizer of a quintic norm-one torus in rank eight -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4000000

private theorem isMaximalTorus_of_isMaximalSplitTorus_of_hasSplitMaximalTorus
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {A : CommGroupScheme (Spec (CommRingCat.of k))} (a : A.toGrp ⟶ G)
    (ha : IsMaximalSplitTorus a) (hG : IsConnectedReductive G) (hs : HasSplitMaximalTorus G) :
    IsMaximalTorus a := by
  obtain ⟨T, t, hT, ht⟩ := hs
  obtain ⟨g, e, he⟩ := (maximalSplitTorusConjugacy k G hG).1 A T a t ha
    (ht.isMaximalSplitTorus hT)
  exact (IsMaximalTorus.comp_iso_iff a (G.innerIso g)).mp (he.symm ▸ ht.iso_comp e)

private theorem isMaximalTorus_of_splitTorus_of_dim_ge_splitRank
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {A : CommGroupScheme (Spec (CommRingCat.of k))} (a : A.toGrp ⟶ G)
    (ha : IsClosedSubgroup a) (hA : IsSplitTorus A.toGrp) (hG : IsConnectedReductive G)
    (hs : HasSplitMaximalTorus G)
    (hrank : haveI := hA.isAffineHom; splitRank G ≤ (Lie.dimension A.toGrp : ℕ∞)) :
    IsMaximalTorus a := by
  let := hA.isAffineHom
  have ha' : IsSplitSubtorus a := ⟨hA, ha⟩
  obtain ⟨I, hI, ⟨e⟩⟩ := hA
  let : IsAffineHom (splitTorus (Spec (CommRingCat.of k)) I).X.hom :=
    (isSplitTorus_splitTorus I).isAffineHom
  have hd : Lie.dimension A.toGrp = Nat.card I :=
    (Lie.targetEquiv e k).finrank_eq.trans (splitTorus.finrank_lieKernel I k)
  rw [hd] at hrank
  exact isMaximalTorus_of_isMaximalSplitTorus_of_hasSplitMaximalTorus
    a (ha'.isMaximalSplitTorus_of_splitRank_le I e hrank) hG hs

private theorem splitRank_eq_torusDimension_of_split_maximalTorus
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (t : T.toGrp ⟶ G)
    (hT : IsSplitTorus T.toGrp) (ht : IsMaximalTorus t) (hG : IsConnectedReductive G) :
    haveI := hT.isAffineHom
    splitRank G = (Lie.dimension T.toGrp : ℕ∞) := by
  let := hT.isAffineHom
  have ht' := ht.isMaximalSplitTorus hT
  obtain ⟨I, hI, ⟨e⟩⟩ := hT
  let := (isSplitTorus_splitTorus I : IsSplitTorus (splitTorus (Spec (CommRingCat.of k)) I)).isAffineHom
  have hd := (Lie.targetEquiv e k).finrank_eq.trans (splitTorus.finrank_lieKernel I k)
  change Lie.dimension T.toGrp = _ at hd
  rw [hd]
  exact ((maximalSplitTorusConjugacy k G hG).2 T t ht' I e).symm

/-- The split rank of a split simply connected group is the cardinality of
the simple-root support of its pinning. -/
theorem SplitPinning.splitRank_eq_card_base_of_isSimplyConnected
    {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (hG : IsSimplyConnected G) :
    splitRank G = (Nat.card p.base.support : ℕ∞) := by
  rw [splitRank_eq_torusDimension_of_split_maximalTorus p.inclusion p.isSplitTorus
    p.isMaximalTorus p.isConnectedReductive, p.torusDimension_eq_card_base_of_isSimplyConnected hG]

private theorem derived_rank_le_four_of_splitCentralizer
    {k : Type u} [Field k] {G M D : GroupScheme (Spec (CommRingCat.of k))}
    {A : CommGroupScheme (Spec (CommRingCat.of k))}
    (hG : IsConnectedReductive G) (hM : IsConnectedReductive M)
    (hD : IsConnectedReductive D) (hs : HasSplitMaximalTorus G) (hrank : splitRank G = 8)
    (a : A.toGrp ⟶ G) (ha : IsClosedSubgroup a) (hA : IsSplitTorus A.toGrp)
    (hAdim : haveI := hA.isAffineHom; Lie.dimension A.toGrp = 4)
    (j : M ⟶ G) (hj : (torusCentralizer a).IsRepresentedBy j) (hjc : IsClosedSubgroup j)
    (d : D ⟶ M) (hd : IsDerivedSubgroup d) : splitRank D ≤ 4 := by
  obtain ⟨T, t, hT, ht, htG⟩ := exists_split_maximalTorus_of_torusCentralizer
    hG hs a ⟨hA, ha⟩ j hj
  let aM := torusCentralizerFactor a hj
  have haM : IsClosedSubgroup aM := isClosedSubgroup_torusCentralizerFactor a hj hjc ha
  have haC := isCentral_torusCentralizerFactor a hj
  obtain ⟨U, u, hU, hu, hle⟩ := hd.exists_split_maximalTorus_with_rank_bound
    hM aM hA haM haC t hT ht
  let := hA.isAffineHom
  let := hT.isAffineHom
  let := hU.isAffineHom
  have hTdim : Lie.dimension T.toGrp = 8 := by
    have he := (splitRank_eq_torusDimension_of_split_maximalTorus (t ≫ j) hT htG hG).symm.trans hrank
    exact_mod_cast he
  change Lie.dimension A.toGrp + Lie.dimension U.toGrp ≤ Lie.dimension T.toGrp at hle
  rw [hAdim, hTdim] at hle
  have hUdim : Lie.dimension U.toGrp ≤ 4 := by omega
  rw [splitRank_eq_torusDimension_of_split_maximalTorus u hU hu hD]
  exact_mod_cast hUdim

section Quintic

variable (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]

local notation "S" => Spec (CommRingCat.of F)
local notation "b" => algebraBaseMap F L
local notation "B" => GroupScheme.baseChange b
local notation "C" => CommGroupScheme.baseChange b
local notation "N" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) L
local notation "Nₗ" => Functor.obj C N

private def normOneSplitIso : (Nₗ).toGrp ≅ splitTorus (Spec (CommRingCat.of L))
    {τ : L →ₐ[F] L // τ ≠ AlgHom.id F L} :=
  WeilGm.normOneSeparableEmbeddingIso F L L
    (fun x => Normal.splits (inferInstance : Normal F L) x) (AlgHom.id F L)

private theorem normOneSplit : IsSplitTorus (Nₗ).toGrp :=
  IsSplitTorus.of_iso (normOneSplitIso F L) (isSplitTorus_splitTorus _)

private theorem normOneSplit_dimension :
    haveI := (normOneSplit F L).isAffineHom
    Lie.dimension (Nₗ).toGrp = Module.finrank F L - 1 := by
  let := (normOneSplit F L).isAffineHom
  let I := {τ : L →ₐ[F] L // τ ≠ AlgHom.id F L}
  let : IsAffineHom (splitTorus (Spec (CommRingCat.of L)) I).X.hom :=
    (isSplitTorus_splitTorus I).isAffineHom
  exact (Lie.targetEquiv (normOneSplitIso F L) L).finrank_eq.trans
    ((splitTorus.finrank_lieKernel I L).trans
      (WeilGm.normOneSeparableEmbedding_card F L L
        (fun x => Normal.splits (inferInstance : Normal F L) x) (AlgHom.id F L)))

omit [FiniteDimensional F L] [IsGalois F L] in
private theorem represents_subtorusCentralizer_baseChange
    {G M : GroupScheme S} {A : CommGroupScheme S} (a : A.toGrp ⟶ G) (j : M ⟶ G)
    (hj : (torusCentralizer a).IsRepresentedBy j) :
    (torusCentralizer (T := (C).obj A) ((B).map a)).IsRepresentedBy ((B).map j) := by
  rw [torusCentralizer_baseChange b (T := A) a]
  exact hj.baseChange b

omit [FiniteDimensional F L] [IsGalois F L] in
private theorem exists_rankFourTorusCentralizer_derived_rank_le_four
    {G : GroupScheme S} {A : CommGroupScheme S} (hG : IsSimplyConnected G)
    (hGa : IsAnisotropic G) (hs : HasSplitMaximalTorus ((B).obj G))
    (hrank : splitRank ((B).obj G) = 8) (a : A.toGrp ⟶ G) (ha : IsClosedSubgroup a)
    (hA : IsSplitTorus ((C).obj A).toGrp)
    (hAdim : haveI := hA.isAffineHom; Lie.dimension ((C).obj A).toGrp = 4) :
    ∃ (M : GroupScheme S) (j : M ⟶ G) (D : GroupScheme S) (d : D ⟶ M),
      (torusCentralizer a).IsRepresentedBy j ∧ IsClosedSubgroup j ∧ IsDerivedSubgroup d ∧
      IsConnectedReductive M ∧ HasSplitMaximalTorus ((B).obj M) ∧
      IsSimplyConnected D ∧ IsAnisotropic D ∧ HasSplitMaximalTorus ((B).obj D) ∧
      splitRank ((B).obj D) ≤ 4 := by
  obtain ⟨M, j, D, d, hj, hjc, hd, hM, hMs, hD, hDs⟩ :=
    exists_torusCentralizerDerived_split F L hG hs a ha hA
  let : IsAffineHom M.X.hom := hM.isAffineHom
  have hGL : IsConnectedReductive ((B).obj G) :=
    connectedReductiveFieldExtensionStatement F L G hG.isSemisimple.isConnectedReductive
  have hML : IsConnectedReductive ((B).obj M) :=
    connectedReductiveFieldExtensionStatement F L M hM
  have hDL : IsConnectedReductive ((B).obj D) :=
    connectedReductiveFieldExtensionStatement F L D hD.isSemisimple.isConnectedReductive
  have hdL := hd.baseChange_of_eq b (derivedSubgroup_baseChange_eq_of_field b M)
  have hjL := represents_subtorusCentralizer_baseChange F L a j hj
  have hRankD := derived_rank_le_four_of_splitCentralizer (k := L)
    (G := (B).obj G) (M := (B).obj M) (D := (B).obj D) (A := (C).obj A)
    hGL hML hDL hs hrank ((B).map a) (ha.baseChange b) hA hAdim
    ((B).map j) hjL (hjc.baseChange b) ((B).map d) hdL
  exact ⟨M, j, D, d, hj, hjc, hd, hM, hMs, hD,
    hGa.of_isClosedSubgroup (hd.1.comp hjc), hDs, hRankD⟩

private theorem normOneSplit_dimension_quintic (hL : Module.finrank F L = 5) :
    haveI := (normOneSplit F L).isAffineHom
    Lie.dimension (Nₗ).toGrp = 4 := by
  rw [normOneSplit_dimension F L, hL]

/-- If the ambient group has rank eight over the quintic extension, the
centralizer of a closed norm-one torus has a simply connected derived subgroup
of split rank at most four over that same extension. -/
theorem exists_quinticNormOneCentralizer_derived_rank_le_four
    {G : GroupScheme S} (hL : Module.finrank F L = 5) (hG : IsSimplyConnected G)
    (hGa : IsAnisotropic G) (hs : HasSplitMaximalTorus ((B).obj G))
    (hrank : splitRank ((B).obj G) = 8) (a : (N).toGrp ⟶ G) (ha : IsClosedSubgroup a) :
    ∃ (M : GroupScheme S) (j : M ⟶ G) (D : GroupScheme S) (d : D ⟶ M),
      (torusCentralizer a).IsRepresentedBy j ∧ IsClosedSubgroup j ∧ IsDerivedSubgroup d ∧
      IsConnectedReductive M ∧ HasSplitMaximalTorus ((B).obj M) ∧
      IsSimplyConnected D ∧ IsAnisotropic D ∧ HasSplitMaximalTorus ((B).obj D) ∧
      splitRank ((B).obj D) ≤ 4 :=
  exists_rankFourTorusCentralizer_derived_rank_le_four F L hG hGa hs hrank a ha
    (normOneSplit F L) (normOneSplit_dimension_quintic F L hL)

omit [FiniteDimensional F L] [IsGalois F L] in
private theorem isMaximalTorus_of_splitRank_le_four_of_split_dimension_four
    {G : GroupScheme S} {A : CommGroupScheme S} (hG : IsConnectedReductive G)
    (hs : HasSplitMaximalTorus ((B).obj G)) (hrank : splitRank ((B).obj G) ≤ 4)
    (a : A.toGrp ⟶ G) (ha : IsClosedSubgroup a) (hA : IsSplitTorus ((C).obj A).toGrp)
    (hAdim : haveI := hA.isAffineHom; Lie.dimension ((C).obj A).toGrp = 4) :
    IsMaximalTorus a := by
  let := hA.isAffineHom
  have hGL : IsConnectedReductive ((B).obj G) :=
    connectedReductiveFieldExtensionStatement F L G hG
  have hmaxL : IsMaximalTorus (T := (C).obj A) ((B).map a) :=
    isMaximalTorus_of_splitTorus_of_dim_ge_splitRank
      (k := L) (G := (B).obj G) (A := (C).obj A) ((B).map a) (ha.baseChange b)
      hA hGL hs (by rwa [hAdim])
  exact IsMaximalTorus.of_baseChange (K := L) ha hmaxL

/-- A closed quintic norm-one torus in a group split by the quintic field
is maximal if the split rank over that field is at most four. -/
theorem isMaximalTorus_quinticNormOne_of_splitRank_le_four
    {G : GroupScheme S} (hL : Module.finrank F L = 5) (hG : IsConnectedReductive G)
    (hs : HasSplitMaximalTorus ((B).obj G)) (hrank : splitRank ((B).obj G) ≤ 4)
    (a : (N).toGrp ⟶ G) (ha : IsClosedSubgroup a) :
    IsMaximalTorus a ∧ IsSplitTorus (Nₗ).toGrp :=
  ⟨isMaximalTorus_of_splitRank_le_four_of_split_dimension_four F L hG hs hrank a ha
    (normOneSplit F L) (normOneSplit_dimension_quintic F L hL), normOneSplit F L⟩

private theorem exists_rankFourTorus_of_finite_quinticNormOne
    (hL : Module.finrank F L = 5) {G : GroupScheme S}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (a : (N).toGrp ⟶ G) (ha : IsFinite a.hom.hom.left) :
    ∃ (A : CommGroupScheme S) (i : A.toGrp ⟶ G) (hA : IsSplitTorus ((C).obj A).toGrp),
      IsClosedSubgroup i ∧ (haveI := hA.isAffineHom; Lie.dimension ((C).obj A).toGrp = 4) := by
  let : IsFinite a.hom.hom.left := ha
  have hNt : IsTorus (N).toGrp := WeilGm.normOne_isTorus_of_finite_separable F L
  have hAt := hNt.isTorus_schematicImage a
  let A : CommGroupScheme S := { SchematicImage.image a with comm := hAt.isCommMonObj }
  let i : A.toGrp ⟶ G := SchematicImage.inclusion a
  let q : (N).toGrp ⟶ A.toGrp := SchematicImage.projection a
  have hq : IsIsogeny q := hNt.isIsogeny_schematicImageProjection a
  have hi : IsClosedSubgroup i :=
    inferInstanceAs (IsClosedImmersion (SchematicImage.inclusion a).hom.hom.left)
  let : Smooth A.toGrp.X.hom := hAt.smooth
  let : IsAffineHom A.toGrp.X.hom := inferInstanceAs (IsAffineHom (SchematicImage.image a).X.hom)
  have hNs := normOneSplit F L
  have hA : IsSplitTorus ((C).obj A).toGrp :=
    IsTorus.isSplitTorus_baseChange_of_surjective_hom q hq.2.2 L hNs
  refine ⟨A, i, hA, hi, ?_⟩
  let := hA.isAffineHom
  let := hA.smooth
  let := hNs.isAffineHom
  let := hNs.smooth
  have hdim : Lie.dimension (Nₗ).toGrp = Lie.dimension ((C).obj A).toGrp :=
    Lie.finrank_kernel_eq_of_isogeny ((B).map q) (hq.baseChange b)
  exact hdim.symm.trans (normOneSplit_dimension_quintic F L hL)

private theorem exists_split_maximalTorus_of_not_hasNontrivialPoints
    (D : GroupScheme S) [IsSeparated D.X.hom] (hD : ¬ HasNontrivialPoints D) :
    HasSplitMaximalTorus D := by
  let V := TorusExistence.trivialTorus F
  let e : V.toGrp ≅ Grp.trivial (Over S) := TorusExistence.splitTorusEmptyIso
  let v : V.toGrp ⟶ D := e.hom ≫ kernelUnit D
  have hv : IsClosedSubgroup v := (kernelUnit_isClosedSubgroup D).iso_comp e
  have htotal : SubgroupFunctor.range v = ⊤ := by
    rw [show v = e.hom ≫ kernelUnit D from rfl, SubgroupFunctor.range_iso_comp,
      range_kernelUnit]
    exact ((not_ne_iff.mp fun h => hD ((hasNontrivialPoints_iff_top_ne_bot D).mpr h))).symm
  have hself : torusCentralizer v = SubgroupFunctor.range v := by
    apply le_antisymm ?_ (range_le_torusCentralizer v)
    rw [htotal]
    intro U x _
    exact Subgroup.mem_top x
  have hV : IsSplitTorus V.toGrp := isSplitTorus_splitTorus _
  exact ⟨V, v, hV, isMaximalTorus_of_torusCentralizer_eq hV.isTorus hv hself⟩

omit [FiniteDimensional F L] [IsGalois F L] in
private theorem exists_quinticSplitMaximalTorus_of_rankFour_centralizer
    {G : GroupScheme S} {A : CommGroupScheme S} (hG : IsSimplyConnected G)
    (hGa : IsAnisotropic G) (hs : HasSplitMaximalTorus ((B).obj G))
    (hrank : splitRank ((B).obj G) = 8) (a : A.toGrp ⟶ G) (ha : IsClosedSubgroup a)
    (hA : IsSplitTorus ((C).obj A).toGrp)
    (hAdim : haveI := hA.isAffineHom; Lie.dimension ((C).obj A).toGrp = 4)
    (hsmall : ∀ D : GroupScheme S, IsSimplyConnected D → IsAnisotropic D →
      HasSplitMaximalTorus ((B).obj D) → splitRank ((B).obj D) ≤ 4 → HasNontrivialPoints D →
        ∃ (U : CommGroupScheme S) (u : U.toGrp ⟶ D),
          IsMaximalTorus u ∧ IsSplitTorus ((C).obj U).toGrp) :
    ∃ (T : CommGroupScheme S) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ IsAnisotropic T.toGrp ∧ IsSplitTorus ((C).obj T).toGrp := by
  obtain ⟨M, j, D, d, hj, hjc, hd, hM, hMs, hD, hDa, hDs, hDrank⟩ :=
    exists_rankFourTorusCentralizer_derived_rank_le_four F L hG hGa hs hrank a ha hA hAdim
  have hDtor : ∃ (U : CommGroupScheme S) (u : U.toGrp ⟶ D),
      IsMaximalTorus u ∧ IsSplitTorus ((C).obj U).toGrp := by
    by_cases hDn : HasNontrivialPoints D
    · exact hsmall D hD hDa hDs hDrank hDn
    · let : IsAffineHom D.X.hom := hD.isSemisimple.isConnectedReductive.isAffineHom
      obtain ⟨U, u, hUs, hu⟩ := exists_split_maximalTorus_of_not_hasNontrivialPoints F D hDn
      exact ⟨U, u, hu, hUs.baseChange b⟩
  obtain ⟨U, u, hu, hUs⟩ := hDtor
  obtain ⟨T, t, ht, hTs, _⟩ := hd.exists_maximalTorus_extension_split F L hM hMs u hu hUs
  have hmax := ht.comp_torusCentralizer hM a j hj hjc
  exact ⟨T, t ≫ j, hmax, hGa.of_isClosedSubgroup hmax.2.1, hTs⟩

/-- A closed first quintic norm-one torus and a closed second norm-one torus
in the nontrivial derived centralizer give a quintic-split maximal torus. -/
theorem exists_quinticSplitMaximalTorus_of_normOne_centralizer
    {G : GroupScheme S} (hL : Module.finrank F L = 5) (hG : IsSimplyConnected G)
    (hGa : IsAnisotropic G) (hs : HasSplitMaximalTorus ((B).obj G))
    (hrank : splitRank ((B).obj G) = 8) (a : (N).toGrp ⟶ G) (ha : IsClosedSubgroup a)
    (hsmall : ∀ D : GroupScheme S, IsSimplyConnected D → IsAnisotropic D →
      HasSplitMaximalTorus ((B).obj D) → splitRank ((B).obj D) ≤ 4 → HasNontrivialPoints D →
        ∃ u : (N).toGrp ⟶ D, IsClosedSubgroup u) :
    ∃ (T : CommGroupScheme S) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ IsAnisotropic T.toGrp ∧ IsSplitTorus ((C).obj T).toGrp := by
  apply exists_quinticSplitMaximalTorus_of_rankFour_centralizer F L hG hGa hs hrank a ha
    (normOneSplit F L) (normOneSplit_dimension_quintic F L hL)
  intro D hD hDa hDs hDrank hDn
  obtain ⟨u, hu⟩ := hsmall D hD hDa hDs hDrank hDn
  exact ⟨N, u, isMaximalTorus_quinticNormOne_of_splitRank_le_four F L hL
    hD.isSemisimple.isConnectedReductive hDs hDrank u hu⟩

/-- The successive centralizer argument allows finite maps from both norm-one
tori. Their actual schematic images are split of rank four over the quintic
field, including when the maps arise from simply connected covers. -/
theorem exists_quinticSplitMaximalTorus_of_finite_normOne
    {G : GroupScheme S} (hL : Module.finrank F L = 5) (hG : IsSimplyConnected G)
    (hGa : IsAnisotropic G) (hs : HasSplitMaximalTorus ((B).obj G))
    (hrank : splitRank ((B).obj G) = 8) (a : (N).toGrp ⟶ G) (ha : IsFinite a.hom.hom.left)
    (hsmall : ∀ D : GroupScheme S, IsSimplyConnected D → IsAnisotropic D →
      HasSplitMaximalTorus ((B).obj D) → splitRank ((B).obj D) ≤ 4 → HasNontrivialPoints D →
        ∃ u : (N).toGrp ⟶ D, IsFinite u.hom.hom.left) :
    ∃ (T : CommGroupScheme S) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ IsAnisotropic T.toGrp ∧ IsSplitTorus ((C).obj T).toGrp := by
  let := hG.isSemisimple.isConnectedReductive.isAffineHom
  let := hG.isSemisimple.isConnectedReductive.smooth
  obtain ⟨A, i, hAs, hi, hAdim⟩ := exists_rankFourTorus_of_finite_quinticNormOne F L hL a ha
  apply exists_quinticSplitMaximalTorus_of_rankFour_centralizer F L hG hGa hs hrank i hi hAs hAdim
  intro D hD hDa hDs hDrank hDn
  obtain ⟨u, hu⟩ := hsmall D hD hDa hDs hDrank hDn
  let hDr := hD.isSemisimple.isConnectedReductive
  let := hDr.isAffineHom
  let := hDr.smooth
  obtain ⟨U, v, hUs, hv, hUdim⟩ := exists_rankFourTorus_of_finite_quinticNormOne F L hL u hu
  exact ⟨U, v, isMaximalTorus_of_splitRank_le_four_of_split_dimension_four F L
    hDr hDs hDrank v hv hUs hUdim, hUs⟩

end Quintic

/-- A pair of successive norm-one tori produces an anisotropic maximal torus
over the original field, split by the prescribed quintic extension. -/
def QuinticNormOneCentralizerStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (G : GroupScheme (Spec (CommRingCat.of F))),
    let b := algebraBaseMap F L
    let B := GroupScheme.baseChange b
    let C := CommGroupScheme.baseChange b
    let N := WeilGm.normOneCommGroupScheme (CommRingCat.of F) L
    Module.finrank F L = 5 → IsSimplyConnected G → IsAnisotropic G →
    HasSplitMaximalTorus (B.obj G) → splitRank (B.obj G) = 8 →
    (∃ a : N.toGrp ⟶ G, IsClosedSubgroup a) →
    (∀ D : GroupScheme (Spec (CommRingCat.of F)), IsSimplyConnected D → IsAnisotropic D →
      HasSplitMaximalTorus (B.obj D) → splitRank (B.obj D) ≤ 4 → HasNontrivialPoints D →
        ∃ u : N.toGrp ⟶ D, IsClosedSubgroup u) →
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ IsAnisotropic T.toGrp ∧ IsSplitTorus (C.obj T).toGrp

/-- The split-rank bound and the extension of the derived torus prove the
successive centralizer statement. -/
theorem quinticNormOneCentralizer : QuinticNormOneCentralizerStatement.{u} := by
  intro F L _ _ _ _ _ G b B C N hL hG hGa hs hrank hfirst hsmall
  obtain ⟨a, ha⟩ := hfirst
  exact exists_quinticSplitMaximalTorus_of_normOne_centralizer F L hL hG hGa hs hrank a ha hsmall

/-- The successive centralizer argument with finite norm-one maps. -/
def QuinticFiniteNormOneCentralizerStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
    (G : GroupScheme (Spec (CommRingCat.of F))),
    let b := algebraBaseMap F L
    let B := GroupScheme.baseChange b
    let C := CommGroupScheme.baseChange b
    let N := WeilGm.normOneCommGroupScheme (CommRingCat.of F) L
    Module.finrank F L = 5 → IsSimplyConnected G → IsAnisotropic G →
    HasSplitMaximalTorus (B.obj G) → splitRank (B.obj G) = 8 →
    (∃ a : N.toGrp ⟶ G, IsFinite a.hom.hom.left) →
    (∀ D : GroupScheme (Spec (CommRingCat.of F)), IsSimplyConnected D → IsAnisotropic D →
      HasSplitMaximalTorus (B.obj D) → splitRank (B.obj D) ≤ 4 → HasNontrivialPoints D →
        ∃ u : N.toGrp ⟶ D, IsFinite u.hom.hom.left) →
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G),
      IsMaximalTorus t ∧ IsAnisotropic T.toGrp ∧ IsSplitTorus (C.obj T).toGrp

/-- In the finite-map form the two actual closed image tori retain rank four
and the prescribed splitting field. -/
theorem quinticFiniteNormOneCentralizer : QuinticFiniteNormOneCentralizerStatement.{u} := by
  intro F L _ _ _ _ _ G b B C N hL hG hGa hs hrank hfirst hsmall
  obtain ⟨a, ha⟩ := hfirst
  exact exists_quinticSplitMaximalTorus_of_finite_normOne F L hL hG hGa hs hrank a ha hsmall

end Langlands.GroupScheme
