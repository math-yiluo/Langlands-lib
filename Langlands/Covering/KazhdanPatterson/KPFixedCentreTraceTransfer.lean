import Langlands.JacquetLanglands.LocalValueComparison

/-! # Simultaneous trace transfer from proportional local values -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis JacquetLanglands
open scoped Classical

variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) (Θ : I → Distribution X) (Φ : I → Distribution Y)
    (S : Set X) (T : Set Y)

/-- Near each source point one can find a simultaneous local value vector
which occurs up to a nonzero scalar in the interior of the target set. -/
def HasKPLocalTraceTransfer : Prop :=
  ∀ x ∈ S, ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ y ∈ U, ∃ z ∈ interior T, ∃ (d : ℂ), d ≠ 0 ∧ ∃ a : I → ℂ,
      (∀ i, HasLocalValue μ (Θ i) y (a i)) ∧ ∀ i, HasLocalValue ν (Φ i) z (d * a i)

private theorem simultaneous [Finite I] {x : X} {a : I → ℂ}
    (h : ∀ i, HasLocalValue μ (Θ i) x (a i)) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, ∀ i, HasLocalValue μ (Θ i) y (a i) := by
  choose U ho hx hv using h
  exact ⟨⋂ i, U i, isOpen_iInter_of_finite ho, Set.mem_iInter.mpr hx, fun y hy i =>
    ⟨U i, ho i, Set.mem_iInter.mp hy i, hv i⟩⟩

private theorem functional_value [Finite I] {x : X} {a : I → ℂ}
    (h : ∀ i, HasLocalValue μ (Θ i) x (a i)) (L : (I → ℂ) →ₗ[ℂ] ℂ) :
    HasLocalValue μ (L.comp (LinearMap.pi Θ)) x (L a) := by
  choose U ho hx hv using h
  refine ⟨⋂ i, U i, isOpen_iInter_of_finite ho, Set.mem_iInter.mpr hx, ?_⟩
  intro f hf
  have he : LinearMap.pi Θ f = (∫ y, f y ∂μ) • a := by
    funext i
    change Θ i f = _ * a i
    rw [hv i f (hf.trans (Set.iInter_subset U i)), mul_comm]
  rw [LinearMap.comp_apply, he, map_smul, smul_eq_mul, mul_comm]

variable [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [BorelSpace X] [BorelSpace Y] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    [IsFiniteMeasureOnCompacts ν] [ν.IsOpenPosMeasure]

/-- An arbitrary test on the source locus has a single test on the target
locus giving the same traces for a finite collection of distributions. -/
theorem HasKPLocalTraceTransfer.exists_test [Fintype I]
    (h : HasKPLocalTraceTransfer μ ν Θ Φ S T)
    (hv : ∀ x ∈ S, ∀ i, ∃ a, HasLocalValue μ (Θ i) x a)
    (f : SchwartzBruhat X) (hf : Function.support f ⊆ S) :
    ∃ g : SchwartzBruhat Y, Function.support g ⊆ T ∧ ∀ i, Φ i g = Θ i f := by
  let E : Submodule ℂ (SchwartzBruhat Y) :=
    { carrier := {g | Function.support g ⊆ T}
      zero_mem' := by simp
      add_mem' := by
        intro g g' hg hg' y hy
        by_contra ht
        have h1 : g y = 0 := Classical.byContradiction fun h0 => ht (hg h0)
        have h2 : g' y = 0 := Classical.byContradiction fun h0 => ht (hg' h0)
        exact hy (by change g y + g' y = 0; rw [h1, h2, add_zero])
      smul_mem' := by
        intro c g hg y hy
        apply hg
        intro he
        exact hy (by change c • g y = 0; rw [he, smul_zero]) }
  let A := LinearMap.pi Θ
  let B := LinearMap.pi Φ
  suffices A f ∈ E.map B by
    obtain ⟨g, hg, he⟩ := this
    exact ⟨g, hg, fun i => congrFun he i⟩
  by_contra hn
  obtain ⟨L, hLf, hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hLf
  change (L.comp A) f = (0 : Distribution X) f
  refine eq_of_hasLocalValue_of_support μ _ _ f fun x hx => ?_
  choose a ha using hv x (hf hx)
  obtain ⟨U, hU, hxu, hu⟩ := simultaneous μ Θ ha
  obtain ⟨y, hy, z, hz, d, hd, b, hb, hc⟩ := h x (hf hx) U hU hxu
  have he : b = a := funext fun i => (hb i).unique (hu y hy i)
  subst b
  have hz0 : HasLocalValue ν (L.comp B) z 0 := by
    refine ⟨interior T, isOpen_interior, hz, ?_⟩
    intro g hg
    rw [zero_mul]
    have hmem : L (B g) ∈ (E.map B).map L :=
      ⟨B g, ⟨g, hg.trans interior_subset, rfl⟩, rfl⟩
    rwa [hL, Submodule.mem_bot] at hmem
  have hda : L (d • a) = 0 := (functional_value ν Φ (a := d • a) hc L).unique hz0
  rw [map_smul, smul_eq_mul] at hda
  have hzero := (mul_eq_zero.mp hda).resolve_left hd
  refine ⟨L a, functional_value μ Θ ha L, Set.univ, isOpen_univ, Set.mem_univ _, ?_⟩
  intro g _
  rw [hzero, zero_mul]
  rfl

end Langlands.KazhdanPatterson
