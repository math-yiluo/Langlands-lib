import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceOperators

/-! # Integrating all local factors and computing the infinite table -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical InnerProductSpace BoundedContinuousFunction
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula Langlands.Analysis.OperatorIdeals

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r w

theorem sliceOperators : SliceOperatorsStatement.{r,w} := by
  intro ha hr hb ht F _ _ X _ _ D S₀ I U P N σ A j
  obtain ⟨hc,V,W,hV,hs⟩ := hb D σ N (A.d j)
  have hi (i : NumberField.InfinitePlace F) (a : I (.inl i)) :=
    (hr ha (P.R (.inl i) a) (N.localMeasure (.inl i)) (sliceCompact X i)).2.2
      (hc i) (P.infinite i a) (V i) (hV i)
  choose L hL hmap using hi
  let M : ∀ i a, Submodule ℂ (P.R i a).H
    | .inl i, a => L i a
    | .inr p, a => (P.R (.inr p) a).fixed (W p).toSubgroup
  have tr (i : NumberField.InfinitePlace F) (a : I (.inl i)) :=
    (ha (P.R (.inl i) a) (N.localMeasure (.inl i))).2 (L i a) (hL i a)
  choose φ hφ using tr
  obtain ⟨trace,htab⟩ := ht D N A j (fun k : ∀ i : NumberField.InfinitePlace F, I (.inl i) =>
    fun i => φ i (k i))
  refine ⟨M,trace,?_,?_⟩
  · rintro (i | p) a
    · exact hL i a
    · exact P.finite p a (W p)
  intro b hmem u f T hsep
  obtain ⟨hreg, hInf, hFin⟩ := hs T (A.test j b) f (A.separated j b hmem).1 (A.bound j b) hsep
  have hsub : slicePlaces S₀ ⊆ T := by
    rintro (i | p) hp
    · simp [T, slicePlaces]
    · simp only [T,slicePlaces,Finset.inr_mem_disjSum] at hp ⊢
      exact A.large j hp
  have havg (i : Place F) (h : i ∉ T) (a : I i) :=
    (hr ha (P.R i a) (N.localMeasure i) (sliceUnits X i)).2.1
      (N.unit_open i).measurableSet (N.unit_volume i (fun hi => h (hsub hi)))
  have hint (i : Place F) (a : I i) : Integrable (f i) (N.localMeasure i) := by
    by_cases he : i ∈ T
    · exact (hreg i he).1.integrable_of_hasCompactSupport (hreg i he).2
    · rw [funext (hsep.1 i he)]
      exact (havg i he a).1
  have image (i : Place F) (he : i ∈ T) (a : I i) : ∀ y, P.op N i a (f i) y ∈ M i a := by
    rcases i with i | p
    · exact hmap i a _ (hreg _ he).1 (hreg _ he).2 (hInf i he)
    · exact (hr ha (P.R (.inr p) a) (N.localMeasure (.inr p)) (W p).toSubgroup).1
        _ (hint _ a) (hFin p he)
  refine ⟨fun i a => (ha _ _).1 _ (hint i a), image, ?_, ?_, ?_⟩
  · rintro (i | p) he a hu
    · exact (he (by simp [T,slicePlaces])).elim
    have hp : p ∉ S₀ := fun h => he (hsub (by simpa [slicePlaces]))
    rw [funext (hsep.1 _ he)]
    exact (havg _ he a).2.2 (P.spherical p hp a hu)
  · rintro (i | p) he a hu
    · exact (he (by simp [T,slicePlaces])).elim
    have hp : p ∉ S₀ := fun h => he (hsub (by simpa [slicePlaces]))
    rw [funext (hsep.1 _ he)]
    exact (havg _ he a).2.1 (P.vanishing p hp a hu)
  · intro k
    rw [htab b hmem u hsep k]
    refine Finset.prod_congr rfl fun i _ => ?_
    exact (hφ i (k i) _ (hint _ (k i)) (image _ (by simp [T,slicePlaces]) (k i))).symm

end Langlands.Endoscopy.GlobalPacket.Exhaustion
