import Langlands.Endoscopy.GlobalPacket.Exhaustion.SliceFactors
import Langlands.Global.AdelicL2CommonLevel

/-! # Haar data and separated local factors at cofinal levels -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeData Langlands.TraceFormula

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
namespace SliceFactors

variable {F : Type} [Field F] [NumberField F] (X : HeckeStage F)

private theorem uniform : IsUniformlyIntegral F X.G (sliceUnits X) := by
  obtain ⟨V, hV⟩ := X.levels
  let K := fun i : Place F => if i ∈ slicePlaces V then (⊥ : Subgroup (PlaceGroupPoints F X.G i))
    else sliceUnits X i
  have h : IsUniformlyIntegral F X.G K := by
    apply isUniformlyIntegral_of_le_finiteLocalImage (C := X.D.Kf.toSubgroup) X.D.compact_finite
    intro p
    by_cases hp : p ∈ V
    · simp [K, slicePlaces, hp]
    simp only [K, slicePlaces, Finset.inr_mem_disjSum, hp, ↓reduceIte]
    intro k hk
    let g := ofPlace F X.G (.inr p) k
    have e : ofFinite F X.G (finite F X.G g) = g :=
      ofFinite_finite_of_atPlace_inl (fun i => atPlace_ofPlace_of_ne F X.G (.inr p) (.inl i) (by simp) k)
    refine ⟨finite F X.G g, hV g ⟨?_, ?_, ?_⟩, ?_⟩
    · exact (congrArg (infinite F X.G) e).symm.trans (infinite_ofFinite F X.G _)
    · intro q hq
      exact atPlace_ofPlace_of_ne F X.G (.inr p) (.inr q) (by rintro h; exact hp (Sum.inr.inj h ▸ hq)) k
    · intro q _
      by_cases h : q = p
      · subst q; unfold g; rw [atPlace_ofPlace_same]; exact hk
      · unfold g; rw [atPlace_ofPlace_of_ne F X.G _ _ (by simpa)]
        exact (X.U.K q).one_mem
    · change atPlace F X.G (.inr p) (ofFinite F X.G (finite F X.G g)) = k
      rw [e]; exact atPlace_ofPlace_same F X.G _ _
  apply h.of_eventuallyEq
  filter_upwards [(slicePlaces V).eventually_cofinite_notMem] with i hi
  simp [K, hi]

variable [LocallyOfFiniteType X.G.X.hom]

private theorem openAway (hc : HeckeData.Covers X.U.K) (T : Finset (Place F)) :
    IsOpen {x : AdelicGroupPoints F X.G | ∀ i ∉ T, atPlace F X.G i x ∈ sliceUnits X i} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨C, hC, hcx⟩ := exists_compact_mem_nhds x
  obtain ⟨V, hV⟩ := hc C hC
  have he : ∀ᶠ y in 𝓝 x, ∀ p ∈ V, Sum.inr p ∉ T → atPlace F X.G (.inr p) y ∈ X.U.K p := by
    apply (eventually_all_finset V).mpr
    intro p _
    by_cases hp : Sum.inr p ∈ T
    · exact Eventually.of_forall (fun _ h => (h hp).elim)
    have hy : ∀ᶠ y in 𝓝 x, atPlace F X.G (.inr p) y ∈ X.U.K p :=
      (atPlace F X.G (.inr p)).continuous.continuousAt
        ((X.U.K p).isOpen.mem_nhds (hx (.inr p) hp))
    exact hy.mono (fun _ h _ => h)
  filter_upwards [hcx, he] with y hy h
  rintro (i | p) hi
  · exact Subgroup.mem_top _
  by_cases hp : p ∈ V
  · exact h p hp hi
  exact hV y hy p hp

omit [LocallyOfFiniteType X.G.X.hom] in
private theorem scaleInfinite (σ : Symmetries F X.G) (c : ℂ)
    (u : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i)) :
    ∃ u' : ∀ i : NumberField.InfinitePlace F, X.D.localTests σ (.inl i),
      ∀ g, (∏ i, (u' i).val (atPlace F X.G (.inl i) g)) =
        c * ∏ i, (u i).val (atPlace F X.G (.inl i) g) := by
  let w : NumberField.InfinitePlace F := Classical.arbitrary _
  let a := fun i => if i = w then c else 1
  refine ⟨fun i => a i • u i, fun g => ?_⟩
  change (∏ i, a i * (u i).val (atPlace F X.G (.inl i) g)) = _
  rw [Finset.prod_mul_distrib]
  simp [a, Finset.prod_ite_eq']

end SliceFactors

open SliceFactors in
theorem sliceFactorsStatement : SliceFactorsStatement := by
  intro F _ _ X _ hc S₀ m hm
  constructor
  · have ho : ∀ i, IsOpen (sliceUnits X i : Set (PlaceGroupPoints F X.G i)) := by
      rintro (i | p)
      · exact isOpen_univ
      · exact (X.U.K p).isOpen
    have hk : ∀ i ∉ slicePlaces S₀, IsCompact (sliceUnits X i : Set (PlaceGroupPoints F X.G i)) := by
      rintro (i | p) hi
      · simp [slicePlaces] at hi
      · exact X.U.compact p
    exact ⟨AdelicHaarFactors.ofLocalMeasures F X.G _ _ m hm ho hk (uniform X) (openAway X hc),
      fun _ hi => AdelicHaarFactors.ofLocalMeasures_localMeasure_of_mem F X.G _ _ _ _ _ _ _ _ hi⟩
  intro N σ A j b hb
  obtain ⟨_, _, c, u, hu⟩ := A.separated j b hb
  obtain ⟨u', hu'⟩ := scaleInfinite X σ (((N.scalar : ℝ) : ℂ) * c) u
  refine ⟨u', ?_, ?_⟩
  · rintro (i | p) hi k
    · simp [slicePlaces] at hi
    have hp : p ∉ A.S j := by simpa [slicePlaces] using hi
    simp only [sliceFactors, hp, ↓reduceIte]
    rfl
  intro g
  have he : (∀ i ∉ slicePlaces (A.S j), atPlace F X.G i g ∈ sliceUnits X i) ↔
      ∀ p ∉ A.S j, atPlace F X.G (.inr p) g ∈ X.U.K p := by
    constructor
    · exact fun h p hp => h (.inr p) (by simpa [slicePlaces])
    · rintro h (i | p) hi
      · simp [slicePlaces] at hi
      · exact h p (by simpa [slicePlaces] using hi)
  rw [hu, finiteWeight, NNReal.smul_def, Complex.real_smul]
  simp only [he, slicePlaces, Finset.prod_disjSum]
  split
  · have e : (∏ p ∈ A.S j, sliceFactors X σ (A.S j) u' (A.v j) (.inr p)
        (atPlace F X.G (.inr p) g)) = ∏ p ∈ A.S j, (A.v j p).val (atPlace F X.G (.inr p) g) := by
      exact Finset.prod_congr rfl (fun p hp => by simp [sliceFactors, hp])
    rw [e]
    simp only [sliceFactors, hu']
    ring
  · simp

end Langlands.Endoscopy.GlobalPacket.Exhaustion
