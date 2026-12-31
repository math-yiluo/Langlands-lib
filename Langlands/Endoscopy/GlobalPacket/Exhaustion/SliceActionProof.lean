import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceAction
import Langlands.Representation.Unitary.TemperedComponentGNS

/-! # Pullback and strong integration of the restricted tuple -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Classical Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula Langlands.Archimedean
open Langlands.Analysis

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
universe r w

private theorem pullback {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    [LocallyOfFiniteType X.G.X.hom] (hc : HeckeData.Covers X.U.K)
    {S₀ : Finset (FinitePlace F)} {I : Place F → Type r} {U : ∀ i, Set (I i)}
    (P : AdmissibleFactors.{r,w} X S₀ U) (a : ∀ i, I i) (ha : {i | a i ∉ U i}.Finite) :
    P.Pullback a := by
  let S := slicePlaces S₀ ∪ ha.toFinset
  have outside (i) (hi : i ∉ S) (k) (hk : k ∈ sliceUnits X i) :
      (P.R i (a i)).ρ k (P.R i (a i)).unit = (P.R i (a i)).unit := by
    have ha' : a i ∈ U i := by
      by_contra hn
      exact hi (Finset.mem_union_right _ (ha.mem_toFinset.mpr hn))
    have hs : i ∉ slicePlaces S₀ := fun h => hi (Finset.mem_union_left _ h)
    rcases i with i | p
    · simp [slicePlaces] at hs
    have hp : p ∉ S₀ := by simpa [slicePlaces] using hs
    have hm : (P.R (.inr p) (a (.inr p))).unit ∈
        (P.R (.inr p) (a (.inr p))).fixed (sliceUnits X (.inr p)) := by
      rw [P.spherical p hp _ ha']
      exact Submodule.subset_span rfl
    exact hm k hk
  refine ⟨?_, ?_, S, outside⟩
  · intro i
    apply TemperedComponent.isContinuousRepresentation_of_dense _ _ Set.univ
    · rw [Submodule.span_univ, Submodule.top_coe]; exact dense_univ
    · exact fun x _ => ((P.R i (a i)).continuous x).comp (atPlace F X.G i).continuous
    · intro g
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]; exact ((P.R i (a i)).norm _ _).le
  · intro g
    obtain ⟨C,hC,hg⟩ := exists_compact_mem_nhds g
    obtain ⟨T,hT⟩ := hc C hC
    refine ⟨S ∪ slicePlaces T, ?_⟩
    filter_upwards [hg] with x hx i hi
    apply outside i (fun h => hi (Finset.mem_union_left _ h))
    have ht : i ∉ slicePlaces T := fun h => hi (Finset.mem_union_right _ h)
    rcases i with i | p
    · simp [slicePlaces] at ht
    · exact hT x hx p (by simpa [slicePlaces] using ht)

theorem sliceAction : SliceActionStatement.{r,w} := by
  intro hprod hact hp hr hs F _ _ X _ _ D hc S₀ I U P N σ A h a ha
  have hpb := pullback hc P a ha
  let Q := P.factors a hpb
  obtain ⟨R⟩ := hprod Q
  choose M trace hM using h
  have sep := (hs hc S₀ N.localMeasure (fun i _ => N.local_isHaar i)).2 N σ A
  have H := hact hp hr D σ N Q R (fun i => (P.R i (a i)).ρ) (fun _ _ => rfl)
    hpb.outside A.V A.test A.W (fun j => slicePlaces (A.S j)) (fun j i => M j i (a i))
    (fun j => ⟨1, fun b => by rw [A.norm j b, one_mul]⟩) A.dense A.span
    (fun j i _ => (hM j).1 i (a i))
  suffices h : ∃ B : PacketAction X σ R, ∀ j, ∃ D : A.V j →L[ℂ] (R.V →L[ℂ] R.V),
      (∀ b, D b = B.act (A.test j b)) ∧ ∃ K : Submodule ℂ R.V,
        FiniteDimensional ℂ K ∧ ∀ b y, D b y ∈ K by
    obtain ⟨B,hB⟩ := h
    exact ⟨B.toTestAction,hpb,R,B,rfl,hB⟩
  apply H
  intro j b hb
  obtain ⟨u,hu⟩ := sep j b hb
  obtain ⟨hi,hm,hproj,hz,_⟩ := (hM j).2 b hb u hu
  let f := sliceFactors X σ (A.S j) u (A.v j)
  refine ⟨f, fun i => P.op N i (a i) (f i), hu, fun i => hi i (a i),
    fun i he => hm i he (a i), fun i he => ?_⟩
  by_cases h : a i ∈ U i
  · exact Or.inr (hproj i he _ h)
  · exact Or.inl (hz i he _ h)

end Langlands.Endoscopy.GlobalPacket.Exhaustion
