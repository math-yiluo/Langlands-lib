import Langlands.Covering.KazhdanPatterson.KPSocleAdjacentOrder
import Langlands.Covering.KazhdanPatterson.KPUniformWords

/-! # Order constraints on the Jacquet profiles of the socle from a reordered product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open Langlands.Classification (IsIrreducibleSocle)
open Geometric (blockIndex)

attribute [local instance] trivialCoefficientAction

universe u

/-- Short exactness is preserved when the middle term is replaced along an isomorphism. -/
private theorem isShortExact_comp_iso {G : Type u} [Group G] [TopologicalSpace G]
    {X Y Z Y' : SmoothRep.{0, u, u} ℂ G} {i : X ⟶ Y} {q : Y ⟶ Z}
    (h : Derivative.LevelCalculus.IsShortExact i q) (e : Y ≅ Y') :
    Derivative.LevelCalculus.IsShortExact (i ≫ e.hom) (e.inv ≫ q) := by
  have hinv : ∀ y : Y', SmoothRep.hom e.hom (SmoothRep.hom e.inv y) = y := fun y => by
    change SmoothRep.hom (e.inv ≫ e.hom) y = y
    rw [e.inv_hom_id]
    rfl
  have hinv' : ∀ y : Y, SmoothRep.hom e.inv (SmoothRep.hom e.hom y) = y := fun y => by
    change SmoothRep.hom (e.hom ≫ e.inv) y = y
    rw [e.hom_inv_id]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · intro x y hxy
    apply h.injective
    change SmoothRep.hom e.hom (SmoothRep.hom i x) = SmoothRep.hom e.hom (SmoothRep.hom i y) at hxy
    have h2 := congrArg (SmoothRep.hom e.inv) hxy
    rwa [hinv', hinv'] at h2
  · intro z
    obtain ⟨y, rfl⟩ := h.surjective z
    refine ⟨SmoothRep.hom e.hom y, ?_⟩
    change SmoothRep.hom q (SmoothRep.hom e.inv (SmoothRep.hom e.hom y)) = _
    rw [hinv']
  · ext y
    rw [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      change SmoothRep.hom q (SmoothRep.hom e.inv (SmoothRep.hom e.hom (SmoothRep.hom i x))) = 0
      rw [hinv']
      have hx : SmoothRep.hom i x ∈ LinearMap.range (SmoothRep.hom i).toLinearMap := ⟨x, rfl⟩
      rw [h.exact] at hx
      exact hx
    · intro hy
      have hy' : SmoothRep.hom e.inv y ∈ LinearMap.ker (SmoothRep.hom q).toLinearMap := hy
      rw [← h.exact, LinearMap.mem_range] at hy'
      obtain ⟨x, hx⟩ := hy'
      refine ⟨x, ?_⟩
      change SmoothRep.hom e.hom (SmoothRep.hom i x) = y
      change SmoothRep.hom i x = SmoothRep.hom e.inv y at hx
      rw [hx, hinv]

/-- A morphism followed by an isomorphism is zero only if the morphism is zero. -/
private theorem comp_iso_ne_zero' {G : Type u} [Group G] [TopologicalSpace G]
    {X Y Z : SmoothRep.{0, u, u} ℂ G} (g : X ⟶ Y) (hg : g ≠ 0) (e : Y ≅ Z) : g ≫ e.hom ≠ 0 := by
  intro h
  apply hg
  have h' : (g ≫ e.hom) ≫ e.inv = 0 := by rw [h, Limits.zero_comp]
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h'

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option quotPrecheck false

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The conjugate of a central character by a canonical block lift, restricted along a further
block lift, is the restriction along the lift of the product. -/
theorem kpUniformCenterConj_comp
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ) (g e : Equiv.Perm (Fin m))
    (z : Subgroup.center (kpStandardLevi σ I)) :
    (χ.comp (kpUniformCenterConjHom hd σ (kpUniformPermutationLift_normalizes_standard hd σ g)))
        (kpUniformCenterConj hd σ (kpUniformPermutationLift_normalizes_standard hd σ e) z) =
      χ (kpUniformCenterConj hd σ (kpUniformPermutationLift_normalizes_standard hd σ (g * e)) z) := by
  rw [MonoidHom.comp_apply, kpUniformCenterConjHom_apply]
  congr 1
  have hmem := kpUniformPermutationLift_mul_mem hd σ g e
  have h1 := kpUniformCenterConj_eq_of_inv_mul_mem hd σ hmem
    (kpUniformPermutationLift_normalizes_standard hd σ (g * e))
    (conjugationMembership_mul (kpUniformPermutationLift hd σ g)
      (kpUniformPermutationLift hd σ e) (kpUniformPermutationLift_normalizes_standard hd σ g)
      (kpUniformPermutationLift_normalizes_standard hd σ e)) z
  rw [h1]
  apply Subtype.ext
  apply Subtype.ext
  change (kpUniformPermutationLift hd σ g)⁻¹ * ((kpUniformPermutationLift hd σ e)⁻¹ *
      ((z : kpStandardLevi σ I) : σ.Extension) * kpUniformPermutationLift hd σ e) *
        kpUniformPermutationLift hd σ g =
    (kpUniformPermutationLift hd σ e * kpUniformPermutationLift hd σ g)⁻¹ *
      ((z : kpStandardLevi σ I) : σ.Extension) *
        (kpUniformPermutationLift hd σ e * kpUniformPermutationLift hd σ g)
  group

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The conjugate of a regular central character by a canonical block lift is regular. -/
theorem IsKPUniformRegularCharacter.comp_conj
    {χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ} (hreg : IsKPUniformRegularCharacter hd σ χ)
    (g : Equiv.Perm (Fin m)) :
    IsKPUniformRegularCharacter hd σ
      (χ.comp (kpUniformCenterConjHom hd σ
        (kpUniformPermutationLift_normalizes_standard hd σ g))) := by
  intro e e' h
  have h' : g * e = g * e' := hreg (g * e) (g * e') fun z => by
    rw [← kpUniformCenterConj_comp hd σ χ g e z, ← kpUniformCenterConj_comp hd σ χ g e' z]
    exact h z
  exact mul_left_cancel h'

section PairOrder

variable {p : ℕ} (hp : p + 1 < m)

/-- **Pair order on the socle from a reordered product.** Let `A` be an irreducible cuspidal
representation of the uniform covered Levi with regular central character `χ`, and let `V` be
the irreducible socle of the normalized induction of `A` to the whole cover. Let `g` be a block
permutation with `g p < g (p + 1)`, and suppose the induction of the conjugate of `A` by the
canonical lift of `g` to the covered Levi merging the blocks `p` and `p + 1` is reducible. Then in
every Jacquet profile `e` of `V` the label `g p` precedes the label `g (p + 1)`. -/
theorem HasKPUniformProfile.conj_lt_of_not_isIrreducible
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hirr : letI := D.topology; A.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn I A)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (t : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (t : kpStandardLevi σ I) v = (χ t : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (hfin : letI := D.topology; ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj
      A).HasFiniteLength)
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; IsIrreducibleSocle ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj
      A).representation V.representation)
    (g : Equiv.Perm (Fin m)) (hg : g ⟨p, by omega⟩ < g ⟨p + 1, hp⟩)
    (hred : ¬ (letI := D.topology; ((kpLeviInduction σ D hn
      (kpUniform_roots_subset_adjacentMerge hd hp)).obj
        (kpUniformWord hd σ D A g)).IsIrreducible))
    (e : Equiv.Perm (Fin m)) (he : HasKPUniformProfile hd σ D hn A V e) :
    ProfilePrecedes e (g ⟨p, by omega⟩) (g ⟨p + 1, hp⟩) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let a := kpUniformPermutationLift hd σ g
  let ha := kpUniformPermutationLift_normalizes_standard hd σ g
  let A' := (conjugationFunctor a ha).obj A
  have hA'irr : A'.IsIrreducible := (isIrreducible_conjugationFunctor_obj_iff a ha A).2 hirr
  have hc' : IsKPStandardCuspidal σ D hn I A' :=
    IsKPStandardCuspidal.of_conjugate σ D hn kpLeviParabolicGeometry kpLeviParabolicStages
      kpLeviCuspidalGeometricLemma (Finset.subset_univ I) (Finset.subset_univ I) A A' hc a
      (by rw [kpStandardLevi_univ]; exact Subgroup.mem_top _)
      ⟨_, projection_kpUniformPermutationLift hd σ g⟩ ha ⟨Iso.refl _⟩
  let χ' := χ.comp (kpUniformCenterConjHom hd σ ha)
  have hχ' := conjugationFunctor_obj_central hd σ D A χ hχ ha
  have hreg' : IsKPUniformRegularCharacter hd σ χ' := hreg.comp_conj hd σ g
  -- the rank-one splitting inside the intermediate Levi
  let J := BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge B p hp)
  let hIJ : I ⊆ J := kpUniform_roots_subset_adjacentMerge hd hp
  let VJ := (kpLeviInduction.{u, u} σ D hn hIJ).obj A'
  let sw : Equiv.Perm (Fin m) := BlockShape.adjacentSwap B p hp
  have hsw : sw ≠ 1 := by
    intro h
    have h1 : sw ⟨p, (by omega : p < m)⟩ = ⟨p, (by omega : p < m)⟩ := by rw [h]; rfl
    change Equiv.swap (⟨p, by omega⟩ : Fin m) ⟨p + 1, hp⟩ ⟨p, by omega⟩ = ⟨p, by omega⟩ at h1
    rw [Equiv.swap_apply_left] at h1
    exact absurd (congrArg Fin.val h1) (by simp)
  let w := kpUniformPermutationLift hd σ sw
  let hconj := kpUniformPermutationLift_normalizes_standard hd σ sw
  let A'' := (conjugationFunctor w hconj).obj A'
  have hA''irr : A''.IsIrreducible :=
    (isIrreducible_conjugationFunctor_obj_iff w hconj A').2 hA'irr
  have hwK : w ∈ kpStandardLevi σ J :=
    (kpUniformPermutationLift_mem_adjacentMerge_iff hd σ hp sw).2 (Or.inr rfl)
  have hwI : w ∉ kpStandardLevi σ I := by
    rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
    exact fun h => hsw ((kpUniformPermutationLift_mem_iff hd σ sw).mp h)
  have hwW : KPWeylAssociate σ I I w := ⟨_, projection_kpUniformPermutationLift hd σ sw⟩
  obtain ⟨s, e2, he0, he1⟩ := kpLeviSelfJacquet_two_factor_filtration σ D hn
    kpLeviCuspidalGeometricLemma I J hIJ A' hc' w hwK hwI hwW hconj
    (fun x hxJ hxW hx => kpUniform_adjacentMerge_two_cosets hd σ hp x hxJ hxW hx)
  have hne := isEmpty_equiv_conj_of_regular hd σ D A' hA'irr χ' hχ' hreg' sw hsw
  have hsize : ∀ i, (kpRootShape (m * d) I).size i = d := by
    have hU := kpRootShape_leviRootSubsetEquiv (m * d) B
    intro i
    revert i
    rw [hU]
    intro i
    rfl
  have hnt : Nontrivial VJ := by
    have hpieces (i : Fin 2) : Nonempty ((s.gradedRepresentation i).ρ.Equiv A'.representation) ∨
        Nonempty ((s.gradedRepresentation i).ρ.Equiv A''.representation) := by
      obtain ⟨i, rfl⟩ := e2.surjective i
      fin_cases i
      · exact Or.inl he0
      · exact Or.inr he1
    have hsimple : s.HasSimpleFactors := fun i => by
      rcases hpieces i with h | h
      · obtain ⟨φ⟩ := h
        exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv φ.symm hA'irr
      · obtain ⟨φ⟩ := h
        exact CuspidalSupport.JacquetLength.isIrreducible_of_equiv φ.symm hA''irr
    have hslen : repLength ((kpLeviJacquet.{u, u} σ D hn hIJ).obj VJ).representation = 2 :=
      repLength_eq_of_hasSimpleFactors s hsimple
    have hRnt : Nontrivial ((kpLeviJacquet.{u, u} σ D hn hIJ).obj VJ) :=
      repLength_pos_iff.mp (by rw [hslen]; norm_num)
    by_contra hX
    rw [not_nontrivial_iff_subsingleton] at hX
    let : (kpLeviJacquet.{u, u} σ D hn hIJ).PreservesZeroMorphisms :=
      RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners _
        (kpLeviJacquet_mapsShortExactIntertwiners σ D hn hIJ
          ((kpLeviParabolicGeometry F (m * d) n σ D hn).2.1 I J hIJ))
    have h1 : 𝟙 VJ = 0 := by
      apply SmoothRep.hom_ext'
      ext v
      exact Subsingleton.elim _ _
    have h2 : 𝟙 ((kpLeviJacquet.{u, u} σ D hn hIJ).obj VJ) = 0 := by
      rw [← (kpLeviJacquet.{u, u} σ D hn hIJ).map_id, h1, Functor.map_zero]
    obtain ⟨x, y, hxy⟩ := exists_pair_ne ((kpLeviJacquet.{u, u} σ D hn hIJ).obj VJ)
    apply hxy
    have hx : SmoothRep.hom (𝟙 ((kpLeviJacquet.{u, u} σ D hn hIJ).obj VJ)) x = 0 := by
      rw [h2]
      rfl
    have hy : SmoothRep.hom (𝟙 ((kpLeviJacquet.{u, u} σ D hn hIJ).obj VJ)) y = 0 := by
      rw [h2]
      rfl
    exact hx.trans hy.symm
  obtain ⟨S, hS0, hS1⟩ := SmoothRep.exists_proper_subrepresentation_of_not_irreducible VJ hred
  obtain ⟨hSirr, hQirr, ⟨ψS⟩, ⟨ψQ⟩⟩ := kpUniformRankOneJacquet_of_filtration σ D hn
    kpLeviCuspidalGeometricLemma kpLeviParabolicStages I J hIJ hd hsize A' A''
    hA'irr hA''irr hc' hne s ⟨e2, he0, he1⟩ S hS0 hS1
  let AS := VJ.subrepresentation S
  let AQ := VJ.quotient S
  have hASadm : AS.IsAdmissible :=
    kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory J AS hSirr
  have hAQadm : AQ.IsAdmissible :=
    kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory J AQ hQirr
  -- the central characters of the two Jacquet modules
  have hcS : ∀ (t : Subgroup.center (kpStandardLevi σ I))
      (v : (kpLeviJacquet.{u, u} σ D hn hIJ).obj AS),
      ((kpLeviJacquet.{u, u} σ D hn hIJ).obj AS).representation (t : kpStandardLevi σ I) v =
        (χ' t : ℂ) • v :=
    central_smul_of_iso (SmoothRep.mkIso ψS) (fun t => (χ' t : ℂ)) hχ'
  have hχQ := conjugationFunctor_obj_central hd σ D A χ hχ
    (kpUniformPermutationLift_normalizes_standard hd σ (g * sw))
  have hcQ : ∀ (t : Subgroup.center (kpStandardLevi σ I))
      (v : (kpLeviJacquet.{u, u} σ D hn hIJ).obj AQ),
      ((kpLeviJacquet.{u, u} σ D hn hIJ).obj AQ).representation (t : kpStandardLevi σ I) v =
        ((χ.comp (kpUniformCenterConjHom hd σ
          (kpUniformPermutationLift_normalizes_standard hd σ (g * sw)))) t : ℂ) • v :=
    central_smul_of_iso (SmoothRep.mkIso ψQ ≪≫ kpUniformConjCompIso (hd := hd) (D := D) sw g A)
      _ hχQ
  have hAJS : ∀ e' : Equiv.Perm (Fin m),
      (∃ f : (kpLeviJacquet.{u, u} σ D hn hIJ).obj AS ⟶
        (conjugationFunctor (kpUniformPermutationLift hd σ e')
          (kpUniformPermutationLift_normalizes_standard hd σ e')).obj A, f ≠ 0) → e' = g := by
    rintro e' ⟨f, hf⟩
    exact eq_of_hom_ne_zero_of_central A χ hχ hreg g hcS e' f hf
  have hAJQ : ∀ e' : Equiv.Perm (Fin m),
      (∃ f : (kpLeviJacquet.{u, u} σ D hn hIJ).obj AQ ⟶
        (conjugationFunctor (kpUniformPermutationLift hd σ e')
          (kpUniformPermutationLift_normalizes_standard hd σ e')).obj A, f ≠ 0) →
        e' = g * sw := by
    rintro e' ⟨f, hf⟩
    exact eq_of_hom_ne_zero_of_central A χ hχ hreg (g * sw) hcQ e' f hf
  -- the short exact sequence of inductions to the whole cover
  let hJU : J ⊆ Finset.univ := Finset.subset_univ J
  let IndJ := kpLeviInduction.{u, u} σ D hn hJU
  obtain ⟨st⟩ := (kpLeviParabolicStages F (m * d) n σ D hn).2 I J Finset.univ hIJ hJU
  have hexJ := kpLeviInduction_mapsShortExactIntertwiners σ D hn hJU
    ((kpLeviParabolicGeometry F (m * d) n σ D hn).2.2.1 J Finset.univ hJU)
  have hses0 : Derivative.LevelCalculus.IsShortExact (VJ.subtype S) (VJ.mkQ S) := by
    have h := SmoothRep.subrepresentation_quotient_shortExact VJ S
    exact ⟨h.1, h.2.1, h.2.2⟩
  have hses := isShortExact_comp_iso (Derivative.LevelCalculus.isShortExact_map hexJ hses0)
    (st.app A')
  have hdich := hasKPUniformProfile_or_of_isShortExact A' hc' χ' hχ' hreg' hA'irr hses g⁻¹
  have hconv : ∀ X : SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ),
      HasKPUniformProfile hd σ D hn A' X g⁻¹ → HasKPUniformProfile hd σ D hn A X 1 := by
    intro X hX
    have h := (hasKPUniformProfile_conj_iff A X g⁻¹ g).1 hX
    rwa [mul_inv_cancel] at h
  have hlt : (⟨p, by omega⟩ : Fin m) < ⟨p + 1, hp⟩ := by
    rw [Fin.lt_def]
    exact Nat.lt_succ_self p
  have hblk : blockIndex (kpRootShape (m * d) J) ((B).index ⟨p, (by omega : p < m)⟩ ⟨0, hd⟩) =
      blockIndex (kpRootShape (m * d) J) ((B).index ⟨p + 1, hp⟩ ⟨0, hd⟩) := by
    rw [kpRootShape_leviRootSubsetEquiv]
    have h1 := (B).blockIndex_adjacentMerge_index p hp ⟨p, (by omega : p < m)⟩ ⟨0, hd⟩
    have h2 := (B).blockIndex_adjacentMerge_index p hp ⟨p + 1, hp⟩ ⟨0, hd⟩
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact ((B).adjacentCollapse_eq_iff p hp _ _).2 (Or.inr (Or.inl ⟨rfl, rfl⟩))
  rcases hdich with hY | hQ
  · -- the induction of the subrepresentation maps nontrivially to the induction of `A`
    obtain ⟨φ, hφ⟩ := (hasKPUniformProfile_iff_exists_hom A _ 1).1 (hconv _ hY)
    have h1 : kpUniformPermutationLift hd σ 1 ∈ kpStandardLevi σ I := by
      rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
      exact (kpUniformPermutationLift_mem_iff hd σ 1).2 rfl
    let E : (conjugationFunctor (kpUniformPermutationLift hd σ 1)
        (kpUniformPermutationLift_normalizes_standard hd σ 1)).obj A ≅ A :=
      conjugationFunctorInnerIso ⟨kpUniformPermutationLift hd σ 1, h1⟩ A
    let gmap := φ ≫ ((kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).mapIso E).hom
    have hgmap : gmap ≠ 0 := comp_iso_ne_zero' φ hφ _
    have hYe := HasKPUniformProfile.of_socle A hc χ hχ hreg hfin V hV gmap hgmap he
    exact HasKPUniformProfile.blockOrder (i := ⟨p, (by omega : p < m)⟩) (j := ⟨p + 1, hp⟩)
      A hirr hc hIJ AS hASadm g hAJS hYe hlt hblk
  · -- the induction of the quotient has the reversed order
    have hord := HasKPUniformProfile.blockOrder (i := ⟨p, (by omega : p < m)⟩) (j := ⟨p + 1, hp⟩)
      A hirr hc hIJ AQ hAQadm (g * sw) hAJQ (hconv _ hQ) hlt hblk
    have hord' : (g * sw) ⟨p, (by omega : p < m)⟩ < (g * sw) ⟨p + 1, hp⟩ := hord
    have h1 : (g * sw) ⟨p, (by omega : p < m)⟩ = g ⟨p + 1, hp⟩ := by
      change g (Equiv.swap (⟨p, by omega⟩ : Fin m) ⟨p + 1, hp⟩ ⟨p, by omega⟩) = _
      rw [Equiv.swap_apply_left]
    have h2 : (g * sw) ⟨p + 1, hp⟩ = g ⟨p, (by omega : p < m)⟩ := by
      change g (Equiv.swap (⟨p, by omega⟩ : Fin m) ⟨p + 1, hp⟩ ⟨p + 1, hp⟩) = _
      rw [Equiv.swap_apply_right]
    rw [h1, h2] at hord'
    exact absurd hg (not_lt.2 hord'.le)

end PairOrder

end Langlands.KazhdanPatterson
