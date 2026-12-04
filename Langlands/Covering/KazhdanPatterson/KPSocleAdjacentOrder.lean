import Langlands.Covering.KazhdanPatterson.KPUniformJacquetProfiles
import Langlands.Covering.KazhdanPatterson.KPUniformRankOneJacquet
import Langlands.Covering.KazhdanPatterson.KPUniformWeylCosets
import Langlands.Covering.KazhdanPatterson.KPLeviAdmissibility
import Langlands.Covering.KazhdanPatterson.CoverTwoBlockLengthTwo
import Langlands.Representation.Aubert.General.SupportCategoryInductionJacquetReduction

/-! # Adjacent order constraints on the Jacquet profiles of the socle of a regular product -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (IsIrreducibleSocle)
open Geometric (blockIndex)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- A functor preserving zero morphisms sends a zero smooth representation to a zero one. -/
private theorem nontrivial_of_functor_obj' {G H : Type u} [Group G] [TopologicalSpace G]
    [Group H] [TopologicalSpace H]
    (Φ : SmoothRep.{0, u, u} ℂ G ⥤ SmoothRep.{0, u, u} ℂ H) [Φ.PreservesZeroMorphisms]
    (X : SmoothRep.{0, u, u} ℂ G) [Nontrivial (Φ.obj X)] : Nontrivial X := by
  by_contra hX
  rw [not_nontrivial_iff_subsingleton] at hX
  have h1 : 𝟙 X = 0 := by
    apply SmoothRep.hom_ext'
    ext v
    exact Subsingleton.elim _ _
  have h2 : 𝟙 (Φ.obj X) = 0 := by
    rw [← Φ.map_id, h1, Φ.map_zero]
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Φ.obj X)
  apply hab
  have ha : SmoothRep.hom (𝟙 (Φ.obj X)) a = SmoothRep.hom (0 : Φ.obj X ⟶ Φ.obj X) a := by
    rw [h2]
  have hb : SmoothRep.hom (𝟙 (Φ.obj X)) b = SmoothRep.hom (0 : Φ.obj X ⟶ Φ.obj X) b := by
    rw [h2]
  exact ha.trans hb.symm

private theorem uniform_size_of_eq'' {r d : ℕ} (C B' : BlockShape r) (hC : C = B')
    (hB : ∀ i, B'.size i = d) (i : Fin C.length) : C.size i = d := by
  subst hC
  exact hB i

/-- Normalized induction between covered standard Levis of any rank is nonzero on nonzero
representations. -/
theorem nontrivial_kpLeviInduction_of_rank {r : ℕ}
    (σ' : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (D' : LocalSplitData (projection σ')) {I' K' : Finset (Fin (r - 1))} (hIK : I' ⊆ K')
    (ρ : letI : TopologicalSpace σ'.Extension := D'.topology
      SmoothRep.{0, u, u} ℂ (kpStandardLevi σ' I'))
    [Nontrivial ρ] :
    letI : TopologicalSpace σ'.Extension := D'.topology
    Nontrivial ((kpLeviInduction.{u, u} σ' D' hn hIK).obj ρ) := by
  let _ : TopologicalSpace σ'.Extension := D'.topology
  have : IsTopologicalGroup σ'.Extension := D'.isTopologicalGroup
  obtain ⟨h1, h2, -, -⟩ := kpStandardLevi_topology σ' D' hn K'
  have : Nontrivial ((SmoothRep.pullbackFunctor (Aubert.General.subgroupOfContinuousEquiv
      (kpStandardLevi_mono σ' hIK))).obj ρ) := by
    change Nontrivial ρ
    infer_instance
  exact Aubert.General.nontrivial_normalizedInduction
    (kpStandard_isSemidirectDecomposition_of_subset σ' D' hn hIK)
    ((kpStandardUnipotent_isClosed σ' D' hn I').preimage continuous_subtype_val)
    (kpStandard_projection_continuous σ' D' hn hIK) _

/-- In a block permutation `e` describing a Jacquet profile (the label `e i` sits at position `i`),
the label `i` occurs before the label `j`. -/
def ProfilePrecedes {m : ℕ} (e : Equiv.Perm (Fin m)) (i j : Fin m) : Prop :=
  e.symm i < e.symm j

set_option quotPrecheck false

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- Under a regular central character `χ` of `A`, a representation on which the center acts by
`χ` maps nontrivially to the conjugate of `A` by the canonical lift of a block permutation `e`
only if `e = 1`. -/
theorem eq_one_of_hom_of_central
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (t : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (t : kpStandardLevi σ I) v = (χ t : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (W : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hW : letI := D.topology; ∀ (t : Subgroup.center (kpStandardLevi σ I)) (v : W),
      W.representation (t : kpStandardLevi σ I) v = (χ t : ℂ) • v)
    (e : Equiv.Perm (Fin m))
    (g : letI := D.topology; W ⟶ (conjugationFunctor (kpUniformPermutationLift hd σ e)
      (kpUniformPermutationLift_normalizes_standard hd σ e)).obj A)
    (hg : g ≠ 0) : e = 1 := by
  let : TopologicalSpace σ.Extension := D.topology
  have h1 : kpUniformPermutationLift hd σ 1 ∈ kpStandardLevi σ I := by
    rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
    exact (kpUniformPermutationLift_mem_iff hd σ 1).2 rfl
  refine eq_of_hom_ne_zero_of_central A χ hχ hreg (V := W) 1 ?_ e g hg
  intro t v
  have ht : (χ.comp (kpUniformCenterConjHom hd σ
      (kpUniformPermutationLift_normalizes_standard hd σ 1))) t = χ t := by
    rw [MonoidHom.comp_apply, kpUniformCenterConjHom_apply, kpUniformCenterConj_of_mem hd σ h1]
  rw [ht]
  exact hW t v

/-- Under a regular central character, an irreducible representation of the uniform covered Levi
is not equivalent to its conjugate by the canonical lift of a nontrivial block permutation. -/
theorem isEmpty_equiv_conj_of_regular
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hirr : letI := D.topology; A.IsIrreducible)
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (t : Subgroup.center (kpStandardLevi σ I)) (v : A),
      A.representation (t : kpStandardLevi σ I) v = (χ t : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (e : Equiv.Perm (Fin m)) (he : e ≠ 1) :
    letI := D.topology
    IsEmpty (A.representation.Equiv ((conjugationFunctor (kpUniformPermutationLift hd σ e)
      (kpUniformPermutationLift_normalizes_standard hd σ e)).obj A).representation) := by
  let : TopologicalSpace σ.Extension := D.topology
  refine ⟨fun φ => he ?_⟩
  have hnt : Nontrivial A := by
    let : A.representation.IsIrreducible := hirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ I)) A.representation.asModule
  refine eq_one_of_hom_of_central hd σ D A χ hχ hreg A hχ e (SmoothRep.mkIso φ).hom ?_
  intro h0
  obtain ⟨v, hv⟩ := exists_ne (0 : A)
  apply hv
  have h1 : SmoothRep.hom (SmoothRep.mkIso φ).hom v = 0 := by rw [h0]; rfl
  exact Langlands.Aubert.General.hom_hom_injective_of_iso (SmoothRep.mkIso φ) (h1.trans (map_zero _).symm)

section AdjacentOrder

variable {p : ℕ} (hp : p + 1 < m)

/-- **Adjacent order on the socle.** Let `A` be an irreducible cuspidal representation of the
uniform covered Levi with regular central character `χ`, and let `V` be the irreducible socle of
the normalized induction of `A` to the whole cover. If the induction of `A` to the covered Levi
merging the blocks `p` and `p + 1` is reducible, in every Jacquet profile `e` of `V` the label `p`
precedes the label `p + 1`: `e⁻¹ p < e⁻¹ (p + 1)`. -/
theorem HasKPUniformProfile.adjacent_lt_of_not_isIrreducible
    (A' : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA'irr : letI := D.topology; A'.IsIrreducible)
    (hc : IsKPStandardCuspidal σ D hn I A')
    (χ : Subgroup.center (kpStandardLevi σ I) →* ℂˣ)
    (hχ : letI := D.topology; ∀ (t : Subgroup.center (kpStandardLevi σ I)) (v : A'),
      A'.representation (t : kpStandardLevi σ I) v = (χ t : ℂ) • v)
    (hreg : IsKPUniformRegularCharacter hd σ χ)
    (hfin : letI := D.topology; ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj
      A').HasFiniteLength)
    (V : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ Finset.univ))
    (hV : letI := D.topology; IsIrreducibleSocle ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj
      A').representation V.representation)
    (hred : ¬ (letI := D.topology; ((kpLeviInduction σ D hn
      (kpUniform_roots_subset_adjacentMerge hd hp)).obj A').IsIrreducible))
    (e : Equiv.Perm (Fin m))
    (he : HasKPUniformProfile hd σ D hn A' V e) :
    ProfilePrecedes e ⟨p, by omega⟩ ⟨p + 1, hp⟩ := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let J := BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge B p hp)
  let hIJ : I ⊆ J := kpUniform_roots_subset_adjacentMerge hd hp
  let VJ := (kpLeviInduction.{u, u} σ D hn hIJ).obj A'
  let sw := BlockShape.adjacentSwap B p hp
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
    kpLeviCuspidalGeometricLemma I J hIJ A' hc w hwK hwI hwW hconj
    (fun g hgJ hgW hg => kpUniform_adjacentMerge_two_cosets hd σ hp g hgJ hgW hg)
  have hne := isEmpty_equiv_conj_of_regular hd σ D A' hA'irr χ hχ hreg sw hsw
  have hsize : ∀ i, (kpRootShape (m * d) I).size i = d :=
    uniform_size_of_eq'' _ (B) (kpRootShape_leviRootSubsetEquiv (m * d) B) (fun _ => rfl)
  -- the intermediate induction is nonzero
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
    let : (kpLeviJacquet.{u, u} σ D hn hIJ).PreservesZeroMorphisms :=
      RepresentedParabolic.preservesZeroMorphisms_of_mapsShortExactIntertwiners _
        (kpLeviJacquet_mapsShortExactIntertwiners σ D hn hIJ
          ((kpLeviParabolicGeometry F (m * d) n σ D hn).2.1 I J hIJ))
    exact nontrivial_of_functor_obj' (kpLeviJacquet.{u, u} σ D hn hIJ) VJ
  obtain ⟨S, hS0, hS1⟩ := SmoothRep.exists_proper_subrepresentation_of_not_irreducible VJ hred
  obtain ⟨hSirr, -, ⟨ψ⟩, -⟩ := kpUniformRankOneJacquet_of_filtration σ D hn
    kpLeviCuspidalGeometricLemma kpLeviParabolicStages I J hIJ hd hsize A' A''
    hA'irr hA''irr hc hne s ⟨e2, he0, he1⟩ S hS0 hS1
  let AS := VJ.subrepresentation S
  have hAJ : ∀ e' : Equiv.Perm (Fin m),
      (∃ g : (kpLeviJacquet.{u, u} σ D hn hIJ).obj AS ⟶
        (conjugationFunctor (kpUniformPermutationLift hd σ e')
          (kpUniformPermutationLift_normalizes_standard hd σ e')).obj A', g ≠ 0) → e' = 1 := by
    rintro e' ⟨g, hg⟩
    exact eq_one_of_hom_of_central hd σ D A' χ hχ hreg _
      (central_smul_of_iso (SmoothRep.mkIso ψ) (fun t => (χ t : ℂ)) hχ) e' g hg
  have hASadm : AS.IsAdmissible :=
    kpStandardLevi_isAdmissible_of_isIrreducible σ D hn kpLeviCuspidalTheory J AS hSirr
  -- the induction of `AS` maps injectively to the induction of `A'`
  let hJU : J ⊆ Finset.univ := Finset.subset_univ J
  let IndJ := kpLeviInduction.{u, u} σ D hn hJU
  obtain ⟨st⟩ := (kpLeviParabolicStages F (m * d) n σ D hn).2 I J Finset.univ hIJ hJU
  let ι : AS ⟶ VJ := VJ.subtype S
  have hι : Function.Injective (SmoothRep.hom ι) :=
    (SmoothRep.subrepresentation_quotient_shortExact VJ S).1
  let gmap : IndJ.obj AS ⟶ (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ I)).obj A' :=
    IndJ.map ι ≫ st.hom.app A'
  have hinj : Function.Injective (SmoothRep.hom gmap) := by
    have h1 := Derivative.LevelCalculus.map_injective_of_exact
      (kpLeviInduction_mapsShortExactIntertwiners σ D hn hJU
        ((kpLeviParabolicGeometry F (m * d) n σ D hn).2.2.1 J Finset.univ hJU)) ι hι
    have h2 := Langlands.Aubert.General.hom_hom_injective_of_iso (st.app A')
    exact h2.comp h1
  have hntS : Nontrivial AS := by
    let : AS.representation.IsIrreducible := hSirr
    exact IsSimpleModule.nontrivial (MonoidAlgebra ℂ (kpStandardLevi σ J)) AS.representation.asModule
  have hntY : Nontrivial (IndJ.obj AS) := nontrivial_kpLeviInduction_of_rank hn σ D hJU AS
  have hg0 : gmap ≠ 0 := by
    intro h0
    obtain ⟨y, hy⟩ := exists_ne (0 : IndJ.obj AS)
    apply hy
    apply hinj
    have : SmoothRep.hom gmap y = 0 := by rw [h0]; rfl
    rw [this, map_zero]
  have hY := HasKPUniformProfile.of_socle A' hc χ hχ hreg hfin V hV gmap hg0 he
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
  have hord := HasKPUniformProfile.blockOrder (i := ⟨p, (by omega : p < m)⟩) (j := ⟨p + 1, hp⟩)
    A' hA'irr hc hIJ AS hASadm 1 hAJ hY hlt hblk
  simpa only [ProfilePrecedes, Equiv.Perm.one_apply] using hord

end AdjacentOrder

end Langlands.KazhdanPatterson
