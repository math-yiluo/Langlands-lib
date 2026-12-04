import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGeometricLemmaProof
import Langlands.Covering.KazhdanPatterson.UniformAdjacentOrder
import Langlands.Covering.KazhdanPatterson.KPUniformSelfJacquetFiltration

/-! # The coarse Jacquet filtration of a uniform cuspidal induction at an adjacent merge -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory Aubert.General
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m d n : ℕ} (hd : 0 < d)
  (σ : CentralTwoCocycle (GeneralLinear (m * d) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "B" => BlockShape.uniform m d hd
local notation "I" => BlockShape.leviRootSubsetEquiv (m * d) B

variable {k : ℕ} (hk : k + 1 < m)

local notation "J" => BlockShape.leviRootSubsetEquiv (m * d) (BlockShape.adjacentMerge B k hk)
local notation "hIJ" => kpUniform_roots_subset_adjacentMerge hd hk

private def inductionConjugateIso {I' : Finset (Fin (m * d - 1))} (hI' : I' = I) (h' : I' ⊆ J)
    (g : σ.Extension)
    (hg' : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I' ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (hg : ∀ x : σ.Extension, x ∈ kpStandardLevi σ I ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I)
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    (kpLeviInduction σ D hn h').obj ((conjugationFunctor g hg').obj A) ≅
      (kpLeviInduction σ D hn hIJ).obj ((conjugationFunctor g hg).obj A) := by
  subst hI'
  exact Iso.refl _

private theorem nonempty_grade_iso (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (w : Equiv.Perm (Fin (m * d))) (e : Equiv.Perm (Fin m)) (hw : w = (B).blockPermutation e)
    (hs : BlocksInto I J w) (hI' : conjugateRoots I w = I)
    (hconj : ∀ x : σ.Extension, x ∈ kpStandardLevi σ (conjugateRoots I w) ↔
      (kpPermutationLift σ w)⁻¹ * x * kpPermutationLift σ w ∈ kpStandardLevi σ I)
    (X : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ J))
    (hX : letI := D.topology; letI := D.isTopologicalGroup;
      Nonempty (X ≅ (kpLeviInduction σ D hn (conjugateRoots_subset hs)).obj
        ((conjugationFunctor (kpPermutationLift σ w) hconj).obj A))) :
    letI := D.topology
    letI := D.isTopologicalGroup
    Nonempty (X ≅ (kpLeviInduction σ D hn hIJ).obj
      ((conjugationFunctor (kpUniformPermutationLift hd σ e)
        (kpUniformPermutationLift_normalizes_standard hd σ e)).obj A)) := by
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  subst hw
  obtain ⟨φ⟩ := hX
  exact ⟨φ ≪≫ inductionConjugateIso hd σ D hn hk hI' (conjugateRoots_subset hs) _ hconj
    (kpUniformPermutationLift_normalizes_standard hd σ e) A⟩

set_option maxHeartbeats 1500000 in
/-- The Jacquet module along an adjacent merge of a cuspidal induction from the uniform covered
Levi has a filtration whose grades are relative inductions of conjugates. The words of the
conjugates are distinct and list the two merged source labels in increasing order. -/
theorem kpUniformAdjacentMergeFiltration
    (A : letI := D.topology; SmoothRep.{0, u, u} ℂ (kpStandardLevi σ I))
    (hA : IsKPStandardCuspidal σ D hn I A) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∃ (l : ℕ) (t : ObjectRepFiltration ((kpLeviJacquet σ D hn (Finset.subset_univ J)).obj
        ((kpLeviInduction σ D hn (Finset.subset_univ I)).obj A)).obj l)
      (ε : Fin l → Equiv.Perm (Fin m)), Function.Injective ε ∧
      (∀ i, ε i ⟨k, by omega⟩ < ε i ⟨k + 1, hk⟩) ∧
      ∀ i, Nonempty (t.smoothGradedObject i ≅ (kpLeviInduction σ D hn hIJ).obj
        ((conjugationFunctor (kpUniformPermutationLift hd σ (ε i))
          (kpUniformPermutationLift_normalizes_standard hd σ (ε i))).obj A)) := by
  classical
  let : TopologicalSpace σ.Extension := D.topology
  let : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  obtain ⟨l, s, e, hsurv, hvan⟩ := kpLeviCuspidalGeometricGrades σ D hn
    (Finset.subset_univ I) (Finset.subset_univ J) A hA
  obtain ⟨l', a, t, ht⟩ := ObjectRepFiltration.zeroFactorDeletionTheorem
    ℂ (kpStandardLevi σ J) _ l s (fun i => BlocksInto I J (e i).val) (fun i hi => hvan i hi)
  have hI : kpRootShape (m * d) I = B := kpRootShape_leviRootSubsetEquiv _ _
  have hJ : kpRootShape (m * d) J = BlockShape.adjacentMerge B k hk :=
    kpRootShape_leviRootSubsetEquiv _ _
  have hword (i : Fin l') := uniform_adjacentMerge_surviving_word hd hk F hI hJ
    (e (a i).val).property.1 (a i).property
  choose ε hε using hword
  refine ⟨l', t, ε, fun i i' hii' => ?_, fun i => (hε i).2.2, fun i => ?_⟩
  · have hw : (e (a i).val).val = (e (a i').val).val := by
      rw [(hε i).1, (hε i').1, hii']
    exact a.injective (Subtype.ext (e.injective (Subtype.ext hw)))
  · obtain ⟨φ⟩ := ht i
    let eφ : t.smoothGradedObject i ≅ s.smoothGradedObject (a i).val :=
      SmoothRep.mkIso (show (t.smoothGradedObject i).representation.Equiv
        (s.smoothGradedObject (a i).val).representation from φ)
    obtain ⟨ψ⟩ := nonempty_grade_iso hd σ D hn hk A (e (a i).val).val (ε i) (hε i).1
      (a i).property (hε i).2.1 _ _ (hsurv (a i).val (a i).property)
    exact ⟨eφ ≪≫ ψ⟩

end Langlands.KazhdanPatterson
