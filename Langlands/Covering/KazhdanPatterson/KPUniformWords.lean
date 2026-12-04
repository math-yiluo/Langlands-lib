import Langlands.Covering.KazhdanPatterson.KPAdjacentRelativeJacquet
import Langlands.Covering.KazhdanPatterson.KPUniformSelfJacquetFiltration
import Langlands.Representation.Aubert.General.ConjugationComposition
import Langlands.Representation.Classification.SegmentFullJacquetEdges
import Langlands.Representation.CuspidalSupport.MinimalConjugatingCosetsProof
import Langlands.Covering.KazhdanPatterson.KPUniformJacquetDetection
import Langlands.Covering.KazhdanPatterson.CoverParabolicStagesProof
import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Representation.Filtration.ExactConstituentExtraction
import Langlands.Representation.Filtration.ExactSmoothSubquotients
import Langlands.Representation.Classification.SupercuspidalSupport

/-! # Block-permutation conjugates of a representation of the uniform covered Levi -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape permutation)
open CuspidalSupport Geometric
open NormalizedTwoCocycle.Extension (projection)
open SegmentFullJacquet (adjacentSwap)

attribute [local instance] trivialCoefficientAction

universe u

section Cosets

variable {F : Type u} [Field F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

private theorem uniformWord_blockIndex (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B ((B).blockPermutation e x) = e.symm (blockIndex B x) := by
  have hB : (B).permute e = B := BlockShape.ext_of_size rfl fun _ => rfl
  have h := blockIndex_blockPermutation B e x
  have he := congrArg (fun C : BlockShape (m * d) => (blockIndex C ((B).blockPermutation e x)).val) hB
  exact Fin.ext (he.symm.trans (congrArg Fin.val h))

private theorem uniformWord_blockIndex_symm (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B (((B).blockPermutation e).symm x) = e (blockIndex B x) := by
  have he := uniformWord_blockIndex hd e (((B).blockPermutation e).symm x)
  rw [Equiv.apply_symm_apply] at he
  exact (Equiv.symm_apply_eq e).mp he.symm

/-- Composing two block-permutation lifts lands in the coset of the lift of the product of the
block orderings, taken in the reverse order. -/
theorem kpUniformPermutationLift_mul_mem (e s : Equiv.Perm (Fin m)) :
    (kpUniformPermutationLift hd σ (e * s))⁻¹ *
      (kpUniformPermutationLift hd σ s * kpUniformPermutationLift hd σ e) ∈ kpStandardLevi σ I := by
  rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
  change projection σ ((kpUniformPermutationLift hd σ (e * s))⁻¹ *
      (kpUniformPermutationLift hd σ s * kpUniformPermutationLift hd σ e)) ∈ (B).leviSubgroup F
  rw [map_mul, map_inv, map_mul, projection_kpUniformPermutationLift,
    projection_kpUniformPermutationLift, projection_kpUniformPermutationLift,
    ← map_inv, ← map_mul, ← map_mul, permutation_mem_levi_iff]
  intro a
  change blockIndex B (((B).blockPermutation (e * s)).symm
    ((B).blockPermutation s ((B).blockPermutation e a))) = blockIndex B a
  rw [uniformWord_blockIndex_symm, uniformWord_blockIndex, uniformWord_blockIndex,
    Equiv.Perm.mul_apply, Equiv.apply_symm_apply]
  exact e.apply_symm_apply _

end Cosets

section Words

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- The conjugate of a representation of the uniform covered Levi by the canonical lift of the
block permutation `e`. -/
def kpUniformWord (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (e : Equiv.Perm (Fin m)) :
    letI := D.topology
    SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact (conjugationFunctor (kpUniformPermutationLift hd σ e)
    (kpUniformPermutationLift_normalizes_standard hd σ e)).obj A

private def conjugationObjIsoOfEq {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Subgroup G} {g g' : G} (h : g = g')
    (hg : ∀ x : G, x ∈ M ↔ g⁻¹ * x * g ∈ M) (hg' : ∀ x : G, x ∈ M ↔ g'⁻¹ * x * g' ∈ M)
    (A : SmoothRep.{0, u, u} ℂ M) :
    (conjugationFunctor g hg).obj A ≅ (conjugationFunctor g' hg').obj A := by
  subst h
  exact Iso.refl _

/-- Conjugation by two elements in the same right coset of the subgroup gives isomorphic
representations. -/
def conjugationObjIsoOfCoset {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {M : Subgroup G} (g g' : G) (hm : g'⁻¹ * g ∈ M)
    (hg : ∀ x : G, x ∈ M ↔ g⁻¹ * x * g ∈ M) (hg' : ∀ x : G, x ∈ M ↔ g'⁻¹ * x * g' ∈ M)
    (A : SmoothRep.{0, u, u} ℂ M) :
    (conjugationFunctor g hg).obj A ≅ (conjugationFunctor g' hg').obj A := by
  let μ : M := ⟨g'⁻¹ * g, hm⟩
  have hgμ : g' * (μ : G) = g := by simp [μ]
  have hμ := conjugationMembership_inner μ
  exact (conjugationObjIsoOfEq hgμ.symm hg (conjugationMembership_mul (μ : G) g' hμ hg') A) ≪≫
    (conjugationFunctorCompIsoApp (μ : G) g' hμ hg' A).symm ≪≫
    (conjugationFunctor g' hg').mapIso (conjugationFunctorInnerIso μ A)

/-- The transposed word of a block-permutation conjugate at an adjacent merge is the conjugate by
the product with the adjacent transposition. -/
def kpAdjacentSwappedWordIso (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (k : ℕ) (hk : k + 1 < m) (e : Equiv.Perm (Fin m)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    kpAdjacentSwappedWord hd σ D k hk (kpUniformWord hd σ D A e) ≅
      kpUniformWord hd σ D A (e * adjacentSwap k hk) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let g := kpUniformPermutationLift hd σ e
  let s := kpUniformPermutationLift hd σ ((B).adjacentSwap k hk)
  have hg := kpUniformPermutationLift_normalizes_standard hd σ e
  have hs := kpUniformAdjacentSwap_normalizes hd σ k hk
  exact conjugationFunctorCompIsoApp g s hg hs A ≪≫
    conjugationObjIsoOfCoset (s * g) (kpUniformPermutationLift hd σ (e * adjacentSwap k hk))
      (kpUniformPermutationLift_mul_mem hd σ e (adjacentSwap k hk)) _ _ A

/-- The word of the identity permutation is the original representation. -/
def kpUniformWordOneIso (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI := D.topology
    kpUniformWord hd σ D A 1 ≅ A := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  have h1 : kpUniformPermutationLift hd σ 1 ∈ kpStandardLevi σ I := by
    rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]
    exact (kpUniformPermutationLift_mem_iff hd σ 1).mpr rfl
  let μ : kpStandardLevi σ I := ⟨_, h1⟩
  exact (Iso.refl _ : kpUniformWord hd σ D A 1 ≅ (conjugationFunctor (μ : σ.Extension)
      (conjugationMembership_inner μ)).obj A) ≪≫ conjugationFunctorInnerIso μ A

/-- Every word of an irreducible representation is irreducible. -/
theorem kpUniformWord_isIrreducible (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : letI := D.topology; A.IsIrreducible) (e : Equiv.Perm (Fin m)) :
    letI := D.topology
    (kpUniformWord hd σ D A e).IsIrreducible := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  exact (isIrreducible_conjugationFunctor_obj_iff _ _ A).mpr hA

set_option maxHeartbeats 1500000 in
/-- Every word of a cuspidal representation of the uniform covered Levi is cuspidal: it is a
subquotient of the self-Jacquet module of the cuspidal induction, whose Jacquet modules along
smaller standard Levis vanish. -/
theorem kpUniformWord_isKPStandardCuspidal (hn : (n : F) ≠ 0)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A) (e : Equiv.Perm (Fin m)) :
    IsKPStandardCuspidal σ D hn I (kpUniformWord hd σ D A e) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let P := (kpLeviInduction σ D hn (Finset.subset_univ I)).obj A
  obtain ⟨l, s, ρ, hs⟩ :=
    kpUniformSelfJacquetFullFiltration hd σ D hn kpLeviCuspidalGeometricLemma A hA
  obtain ⟨φ⟩ := hs (ρ.symm e)
  have hW : SmoothRep.IsSubquotient (kpUniformWord hd σ D A (ρ (ρ.symm e)))
      ((kpLeviJacquet σ D hn (Finset.subset_univ I)).obj P) :=
    SmoothRep.IsSubquotient.of_iso_left φ (ObjectRepFiltration.smoothGradedObject_isSubquotient s _)
  rw [Equiv.apply_symm_apply] at hW
  have hsize : ∀ i : Fin (kpRootShape (m * d) I).length, (kpRootShape (m * d) I).size i = d := by
    rw [kpRootShape_leviRootSubsetEquiv]
    exact fun _ => rfl
  intro R hR
  by_contra hne
  have hXne : Nontrivial ((kpLeviJacquet σ D hn hR.subset).obj (kpUniformWord hd σ D A e)) :=
    not_subsingleton_iff_nontrivial.mp hne
  have hsub : SmoothRep.IsSubquotient ((kpLeviJacquet σ D hn hR.subset).obj (kpUniformWord hd σ D A e))
      ((kpLeviJacquet σ D hn (Finset.subset_univ R)).obj P) := by
    have h2 := ExactSmoothTransport.map_isSubquotient (kpLeviJacquet σ D hn hR.subset)
      (kpLeviJacquet_isExact σ D hn hR.subset) hW
    obtain ⟨st⟩ := (kpLeviParabolicStages F (m * d) n σ D hn).1 R I Finset.univ hR.subset
      (Finset.subset_univ I)
    exact h2.of_iso_right (st.app P)
  obtain ⟨hIR, _⟩ := kpUniformJacquet_detects_nontrivial σ D hn kpLeviCuspidalGeometricLemma
    kpLeviParabolicStages I R Finset.univ (Finset.subset_univ I) (Finset.subset_univ R) hd hsize A hA
    _ hsub hXne
  exact (not_subset_of_ssubset hR) hIR

end Words

end Langlands.KazhdanPatterson
