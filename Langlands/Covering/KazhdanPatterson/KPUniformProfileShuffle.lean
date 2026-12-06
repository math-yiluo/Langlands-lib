import Langlands.Covering.KazhdanPatterson.KPUniformJacquetProfiles

/-! # Profiles of an induction from an intermediate Levi are block shuffles -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear (BlockShape)
open CuspidalSupport (blockMap blockIndex_blockPermutation)
open Geometric (blockIndex blockIndex_index)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} {hd : 0 < d}
  {σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

/-- A morphism followed by an isomorphism is zero only if the morphism is zero. -/
private theorem comp_iso_ne_zero' {G : Type u} [Group G] [TopologicalSpace G]
    {X Y Z : SmoothRep.{0, u, u} ℂ G} (g : X ⟶ Y) (hg : g ≠ 0) (e : Y ≅ Z) : g ≫ e.hom ≠ 0 := by
  intro h
  apply hg
  have h' : (g ≫ e.hom) ≫ e.inv = 0 := by rw [h, Limits.zero_comp]
  rwa [Category.assoc, e.hom_inv_id, Category.comp_id] at h'

private theorem uniform_blockIndex_perm' (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B ((B).blockPermutation e x) = e.symm (blockIndex B x) :=
  blockIndex_blockPermutation B e x

private theorem uniform_blockIndex_perm_symm' (e : Equiv.Perm (Fin m)) (x : Fin (m * d)) :
    blockIndex B (((B).blockPermutation e).symm x) = e (blockIndex B x) := by
  have h := uniform_blockIndex_perm' (hd := hd) e (((B).blockPermutation e).symm x)
  have h' : blockIndex B x = e.symm (blockIndex B (((B).blockPermutation e).symm x)) := by
    simpa only [Equiv.apply_symm_apply] using h
  exact ((congrArg e h').trans (e.apply_symm_apply _)).symm

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpStandardLevi_uniform_eq' : kpStandardLevi σ I = leviPreimage B σ := by
  rw [kpStandardLevi, kpRootShape_leviRootSubsetEquiv]

/-- Transport of a Jacquet quotient along an equality of root sets. -/
private theorem exists_hom_of_roots_eq' {I' J : Finset (Fin (m * d - 1))} (hI' : I' = I)
    (hIJ : I ⊆ J) (hI'J : I' ⊆ J)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (T : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) (x : σ.Extension)
    (hx : ∀ y : σ.Extension, y ∈ kpStandardLevi σ I' ↔ x⁻¹ * y * x ∈ kpStandardLevi σ I)
    (g : letI := D.topology;
      (kpLeviJacquet.{u, u} σ D hn hI'J).obj A ⟶ (conjugationFunctor x hx).obj T)
    (hg : g ≠ 0) :
    ∃ (hx' : ∀ y : σ.Extension, y ∈ kpStandardLevi σ I ↔ x⁻¹ * y * x ∈ kpStandardLevi σ I)
      (g' : letI := D.topology;
        (kpLeviJacquet.{u, u} σ D hn hIJ).obj A ⟶ (conjugationFunctor x hx').obj T), g' ≠ 0 := by
  subst hI'
  exact ⟨hx, g, hg⟩

private theorem uniform_size_of_eq' (C : BlockShape (m * d)) (hC : C = B) (i : Fin C.length) :
    C.size i = d := by
  subst hC
  rfl

private theorem uniform_order_of_eq' (C : BlockShape (m * d)) (hC : C = B)
    (E : BlockShape (m * d)) (w : Equiv.Perm (Fin (m * d)))
    (hord : ∀ {i j : Fin C.length}, i < j →
      blockIndex E (C.index i ⟨0, C.positive i⟩) = blockIndex E (C.index j ⟨0, C.positive j⟩) →
        blockMap C C w.symm i < blockMap C C w.symm j) :
    ∀ (i j : Fin m), i < j →
      blockIndex E ((B).index i ⟨0, hd⟩) = blockIndex E ((B).index j ⟨0, hd⟩) →
        blockMap B B w.symm i < blockMap B B w.symm j := by
  subst hC
  intro i j hij hE
  exact hord hij hE

/-- A block permutation `e'` of the uniform shape `BlockShape.uniform m d hd` is a shuffle
relative to a root set `J` if it preserves the order of any two blocks of the uniform shape that
lie in the same block of `kpRootShape (m * d) J`. A block is located by its first index. -/
def IsKPUniformBlockShuffle (hd : 0 < d) (J : Finset (Fin (m * d - 1)))
    (e' : Equiv.Perm (Fin m)) : Prop :=
  ∀ {i j : Fin m}, i < j →
    blockIndex (kpRootShape (m * d) J) ((BlockShape.uniform m d hd).index i ⟨0, hd⟩) =
      blockIndex (kpRootShape (m * d) J) ((BlockShape.uniform m d hd).index j ⟨0, hd⟩) →
    e' i < e' j

/-- **Profiles of an induction from an intermediate Levi are block shuffles.** Let `τ` be an
irreducible cuspidal representation of the uniform covered Levi `M̃_I`, and `A` an admissible
representation of a covered standard Levi `M̃_J ⊇ M̃_I`. If the induction of `A` to the whole
cover has the profile `e` relative to `τ`, then there is a block permutation `e'` that
preserves the order of the fine blocks inside each block of `J`, such that the Jacquet module
of `A` along `M̃_I` has a nonzero morphism to the conjugate of `τ` by the lift of `e * e'`. -/
theorem HasKPUniformProfile.exists_blockShuffle
    (τ : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hirr : letI := D.topology; τ.IsIrreducible) (hc : IsKPStandardCuspidal σ D hn I τ)
    {J : Finset (Fin (m * d - 1))} (hIJ : I ⊆ J)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hA : letI := D.topology; A.IsAdmissible) {e : Equiv.Perm (Fin m)}
    (h : HasKPUniformProfile hd σ D hn τ
      (letI := D.topology; (kpLeviInduction.{u, u} σ D hn (Finset.subset_univ J)).obj A) e) :
    ∃ e' : Equiv.Perm (Fin m), IsKPUniformBlockShuffle hd J e' ∧
      (letI := D.topology
        ∃ g : (kpLeviJacquet.{u, u} σ D hn hIJ).obj A ⟶
          (conjugationFunctor (kpUniformPermutationLift hd σ (e * e'))
            (kpUniformPermutationLift_normalizes_standard hd σ (e * e'))).obj τ, g ≠ 0) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let a := kpUniformPermutationLift hd σ e
  let ha := kpUniformPermutationLift_normalizes_standard hd σ e
  let τ' := (conjugationFunctor a ha).obj τ
  have hirr' : τ'.IsIrreducible := (isIrreducible_conjugationFunctor_obj_iff a ha τ).2 hirr
  have hc' : IsKPStandardCuspidal σ D hn I τ' :=
    IsKPStandardCuspidal.of_conjugate σ D hn kpLeviParabolicGeometry kpLeviParabolicStages
      kpLeviCuspidalGeometricLemma (Finset.subset_univ I) (Finset.subset_univ I) τ τ' hc a
      (by rw [kpStandardLevi_univ]; exact Subgroup.mem_top _)
      ⟨_, projection_kpUniformPermutationLift hd σ e⟩ ha ⟨Iso.refl _⟩
  obtain ⟨f, hf⟩ := (hasKPUniformProfile_iff_exists_hom τ _ e).1 h
  obtain ⟨w, hw, g, hg⟩ := exists_kpLeviJacquet_map_ne_zero_of_induced_map σ D hn
    kpLeviCuspidalTheory (Finset.subset_univ I) (Finset.subset_univ J) A hA τ' hirr' hc' f hf
  have hshape : kpRootShape (m * d) I = B := kpRootShape_leviRootSubsetEquiv _ _
  obtain ⟨hroots, -, hord⟩ := kpUniformConjugateRoots_order
    (uniform_size_of_eq' (hd := hd) _ hshape) w.2.1 hw
  have hord' := uniform_order_of_eq' (hd := hd) _ hshape _ w.val hord
  let x := kpPermutationLift σ w.val
  obtain ⟨hx, g', hg'⟩ := exists_hom_of_roots_eq' hroots hIJ (conjugateRoots_subset hw) A τ' x
    (kpLeviRepresentative_conjugation σ w hw) g hg
  obtain ⟨e', he'⟩ := exists_kpUniformPermutationLift_inv_mul_mem hd σ x
    ⟨w.val, projection_kpPermutationLift σ w.val⟩ hx
  let E := (conjugationFunctorObjIsoOfInvMulMem hx
      (kpUniformPermutationLift_normalizes_standard hd σ e') he' τ').symm ≪≫
    kpUniformConjCompIso (hd := hd) (D := D) e' e τ
  -- the block map of `w⁻¹` is `e'`
  have hmem : ∀ y : Fin (m * d),
      blockIndex B (w.val.symm ((B).blockPermutation e' y)) = blockIndex B y := by
    have h1 := he'
    rw [kpStandardLevi_uniform_eq'] at h1
    change projection σ (x⁻¹ * kpUniformPermutationLift hd σ e') ∈ (B).leviSubgroup F at h1
    rw [map_mul, map_inv, projection_kpPermutationLift, projection_kpUniformPermutationLift,
      ← map_inv, ← map_mul, CuspidalSupport.permutation_mem_levi_iff] at h1
    exact h1
  have hbm : ∀ i : Fin m, blockMap B B w.val.symm i = e' i := by
    intro i
    change blockIndex B (w.val.symm ((B).index i ⟨0, (B).positive i⟩)) = e' i
    have h2 := hmem (((B).blockPermutation e').symm ((B).index i ⟨0, (B).positive i⟩))
    rw [Equiv.apply_symm_apply, uniform_blockIndex_perm_symm'] at h2
    exact h2.trans (congrArg e' (blockIndex_index B i _))
  refine ⟨e', ?_, g' ≫ E.hom, comp_iso_ne_zero' g' hg' E⟩
  intro i j hij hJ
  have := hord' i j hij hJ
  rwa [hbm, hbm] at this

end Langlands.KazhdanPatterson
