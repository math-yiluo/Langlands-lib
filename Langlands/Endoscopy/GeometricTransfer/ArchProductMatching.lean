import Langlands.Endoscopy.GeometricTransfer.ArchProductDual
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Matching on the union of archimedean components -/

noncomputable section
open Filter Set
open scoped Classical
namespace Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Family
open SimultaneousTransfer Weighted.OrbitalGerm

universe u v w
variable {ι : Type} (A : ι → ArchOrbital.{u,v,w}) (m : HaarFrame.{u})
  {B : ArchOrbital.{u,v,w}} (M : ∀ i, Matching (A i).tests B.tests)

/-- A common row is a target index at which all the matching equations apply. -/
def common : Set B.tests.Index := {j | ∀ i, j ∈ (M i).regular}

def componentRow (j : common A M) (i : ι) : (M i).regular := ⟨j.val, j.property i⟩

variable [Fintype ι]

/-- The source indices retain their component tags even when their norms coincide. -/
def matching : Matching (family A m).tests B.tests where
  regular := common A M
  coeff j := ∑ i, Finsupp.embDomain (Function.Embedding.sigmaMk i)
    ((M i).coeff (componentRow A M j i))

theorem coeff_apply (j : common A M) (i : ι) (p : (A i).tests.Index) :
    (matching A m M).coeff j ⟨i, p⟩ = (M i).coeff (componentRow A M j i) p := by
  unfold matching
  dsimp only
  erw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · exact Finsupp.embDomain_apply_self (Function.Embedding.sigmaMk (β := fun k => (A k).tests.Index) i)
      ((M i).coeff (componentRow A M j i)) p
  · intro k _ hki
    apply Finsupp.embDomain_of_notMem_range
    rintro ⟨q, hq⟩
    exact hki (congrArg Sigma.fst hq)
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

theorem row (j : common A M) (f : ∀ i, (A i).tests.Test) :
    (matching A m M).row j f = ∑ i, (M i).row (componentRow A M j i) (f i) := by
  unfold Matching.row matching
  dsimp only
  erw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [Finsupp.linearCombination_embDomain, Finsupp.linearCombination_apply,
    Finsupp.linearCombination_apply, Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply]
  rfl

theorem exists_matches (h : ∀ i, (M i).ExistsMatches) : (matching A m M).ExistsMatches := by
  intro f
  change (∀ i, (A i).tests.Test) at f
  choose g hg using fun i => h i (f i)
  refine ⟨∑ i, g i, fun j => ?_⟩
  rw [map_sum, row A m M j f]
  exact Finset.sum_congr rfl fun i _ => hg i (componentRow A M j i)

theorem determines (i : ι) (h : (M i).Determines) (he : (M i).regular ⊆ common A M) :
    (matching A m M).Determines := fun g hg => h g fun j => hg ⟨j.val, he j.property⟩

theorem unique_transfer (h : ∀ i, (M i).ExistsMatches) (hd : (matching A m M).Determines) :
    ∃! T, (matching A m M).IsTransfer T :=
  transferDescent _ _ _ (exists_matches A m M h) hd

/-- Sum of the continuous component transfers after projection to each component. -/
def transfer (T : ∀ i, (A i).Q →L[ℂ] B.Q) : (family A m).Q →L[ℂ] B.Q :=
  ∑ i, (T i).comp ((ContinuousLinearMap.proj i).comp (equiv A m).toContinuousLinearMap)

theorem transfer_apply (T : ∀ i, (A i).Q →L[ℂ] B.Q) (x : (family A m).Q) :
    transfer A m T x = ∑ i, T i (equiv A m x i) := by
  rw [transfer, sum_apply]
  rfl

theorem transfer_inject (T : ∀ i, (A i).Q →L[ℂ] B.Q) (i : ι) (x : (A i).Q) :
    transfer A m T (inject A m i x) = T i x := by
  rw [transfer_apply, Finset.sum_eq_single i]
  · simp [inject]
  · intro k _ hki
    simp [inject, hki]
  · exact fun hi => False.elim (hi (Finset.mem_univ i))

theorem isTransfer (T : ∀ i, (A i).Q →L[ℂ] B.Q)
    (ht : ∀ i, (M i).IsTransfer (T i).toLinearMap) :
    (matching A m M).IsTransfer (transfer A m T).toLinearMap := by
  intro f j
  change (∀ i, (A i).tests.Test) at f
  change B.tests.eval j.val (transfer A m T ((family A m).proj f)) = _
  rw [transfer_apply, map_sum, row A m M j f]
  exact Finset.sum_congr rfl fun i _ => ht i (f i) (componentRow A M j i)

/-- A neighbourhood of regular source indices prescribes one neighbourhood in each chart. -/
def indices (L : ∀ i, Filter (A i).tests.Index) : Filter (Σ i, (A i).tests.Index) :=
  ⨆ i, Filter.map (Sigma.mk i) (L i)

theorem rows_near (L : ∀ i, Filter (A i).tests.Index) (L' : Filter B.tests.Index)
    (h : ∀ i, RowsNear (M i) (L i) L') : RowsNear (matching A m M) (indices A L) L' := by
  intro U hU
  have hl := Filter.mem_iSup.mp hU
  have ht := Filter.eventually_all.mpr fun i => h i _ (Filter.mem_map.mp (hl i))
  refine ht.mono fun j hj hj' p hp => ?_
  obtain ⟨i, p⟩ := p
  change (⟨i, p⟩ : Σ i, (A i).tests.Index) ∈ U
  apply hj i (hj' i)
  apply Finsupp.mem_support_iff.mpr
  exact fun hzero => Finsupp.mem_support_iff.mp hp ((coeff_apply A m M ⟨j, hj'⟩ i p).trans hzero)

end Langlands.Endoscopy.GeometricTransfer.ArchOrbital.Family
