import Langlands.HarmonicAnalysis.RowTensorDecompositionProof
import Langlands.Representation.Hecke.TestFunction
import Mathlib.MeasureTheory.Group.Integral

/-! # Test-function averaging on a product with principal fibers -/

noncomputable section

namespace Langlands.HarmonicAnalysis.SchwartzBruhat

open Function MeasureTheory MeasureTheory.Measure Set Filter Topology
open Langlands.Hecke.TestFunction (characteristic characteristic_apply isCompact_support)
open scoped _root_.Topology Pointwise

universe u v w z

section ProductAveraging

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {Y : Type w} [TopologicalSpace Y]
  (j : H →* G) (β : H → Y ≃ₜ Y)

private def fiberPoint (z : G × Y) (h : H) : G × Y := (z.1 * j h, β h⁻¹ z.2)

private theorem continuous_fiberPoint (hj : Continuous j)
    (hβ : Continuous (fun p : H × Y => β p.1 p.2)) :
    Continuous fun p : (G × Y) × H => fiberPoint j β p.1 p.2 :=
  (continuous_fst.fst.mul (hj.comp continuous_snd)).prodMk
    (hβ.comp (continuous_snd.inv.prodMk continuous_fst.snd))

omit [IsTopologicalGroup H] in
private theorem exists_fiber_support_bound (hj : IsClosedEmbedding j) (a : SchwartzBruhat (G × Y))
    {K : Set G} (hK : IsCompact K) :
    ∃ L : Set H, IsCompact L ∧ ∀ z : G × Y, z.1 ∈ K → ∀ h ∉ L, a (fiberPoint j β z h) = 0 := by
  let L := j ⁻¹' (K⁻¹ * (Prod.fst '' support (a : G × Y → ℂ)))
  refine ⟨L, hj.isCompact_preimage (hK.inv.mul ((isCompact_support a).image continuous_fst)), ?_⟩
  intro z hz h hh
  by_contra ha
  apply hh
  refine ⟨z.1⁻¹, Set.inv_mem_inv.mpr hz, z.1 * j h, ?_, by simp⟩
  exact ⟨fiberPoint j β z h, ha, rfl⟩

private theorem integrable_fiber_average [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsFiniteMeasureOnCompacts μ]
    (hj : IsClosedEmbedding j) (hβ : Continuous (fun p : H × Y => β p.1 p.2))
    (a : SchwartzBruhat (G × Y)) (z : G × Y) :
    Integrable (fun h => a (fiberPoint j β z h)) μ := by
  obtain ⟨L, hL, hbound⟩ := exists_fiber_support_bound j β hj a (isCompact_singleton (x := z.1))
  exact (a.continuous.comp ((continuous_fiberPoint j β hj.continuous hβ).comp
    (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
    (HasCompactSupport.intro hL (hbound z (mem_singleton _)))

private theorem locallyConstant_fiber_average [LocallyCompactSpace G] [MeasurableSpace H] (μ : Measure H)
    (hj : IsClosedEmbedding j) (hβ : Continuous (fun p : H × Y => β p.1 p.2))
    (a : SchwartzBruhat (G × Y)) :
    IsLocallyConstant fun z => ∫ h, a (fiberPoint j β z h) ∂μ := by
  let f : (G × Y) × H → ℂ := fun p => a (fiberPoint j β p.1 p.2)
  have hf : IsLocallyConstant f :=
    a.locallyConstant.comp_continuous (continuous_fiberPoint j β hj.continuous hβ)
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro z₀
  obtain ⟨K, hK, hKnhds⟩ := exists_compact_mem_nhds z₀.1
  obtain ⟨L, hL, hbound⟩ := exists_fiber_support_bound j β hj a hK
  have hp : ∀ᶠ z in 𝓝 z₀, ∀ h ∈ L, f (z, h) = f (z₀, h) := by
    apply hL.eventually_forall_of_forall_eventually
    intro h _
    have h₁ := hf.eventually_eq (z₀, h)
    have h₂ := (hf.comp_continuous (f := fun p : (G × Y) × H => (z₀, p.2))
      (continuous_const.prodMk continuous_snd)).eventually_eq (z₀, h)
    filter_upwards [h₁, h₂] with q hq₁ hq₂
    exact hq₁.trans hq₂.symm
  have hzK : ∀ᶠ z : G × Y in 𝓝 z₀, z.1 ∈ K :=
    continuous_fst.continuousAt.preimage_mem_nhds hKnhds
  filter_upwards [hp, hzK] with z hz hzK
  apply integral_congr_ae
  exact Eventually.of_forall fun h => by
    by_cases hh : h ∈ L
    · exact hz h hh
    · exact (hbound z hzK h hh).trans (hbound z₀ (mem_of_mem_nhds hKnhds) h hh).symm

end ProductAveraging

section PrincipalAveraging

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {H : Type v} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [MeasurableSpace H] [BorelSpace H]
  {Y : Type w} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
  {X : Type z} [TopologicalSpace X] [T2Space X]

/-- For an open surjection whose fibers are the given translates, integrating tests on
these fibers gives a surjective Schwartz–Bruhat pushforward. -/
theorem exists_principalProductAveraging (j : H →* G) (hj : IsClosedEmbedding j)
    (β : H → Y ≃ₜ Y) (hβ : Continuous (fun p : H × Y => β p.1 p.2))
    (hOne : ∀ y, β 1 y = y) (hMul : ∀ a b y, β (a * b) y = β a (β b y))
    (π : G × Y → X) (hπ : Continuous π) (ho : IsOpenMap π) (hs : Surjective π)
    (hFib : ∀ p q, π p = π q ↔ ∃ h : H, q = (p.1 * j h, β h⁻¹ p.2))
    (μ : Measure H) [μ.IsHaarMeasure] :
    ∃ P : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat X, Surjective P ∧
      ∀ a (g : G) (y : Y), P a (π (g, y)) = ∫ h, a (g * j h, β h⁻¹ y) ∂μ := by
  classical
  let I (a : SchwartzBruhat (G × Y)) (p : G × Y) := ∫ h, a (fiberPoint j β p h) ∂μ
  have hInt (a : SchwartzBruhat (G × Y)) (p : G × Y) :
      Integrable (fun h => a (fiberPoint j β p h)) μ := integrable_fiber_average j β μ hj hβ a p
  have hEq (a : SchwartzBruhat (G × Y)) (p q : G × Y) (hpq : π p = π q) : I a p = I a q := by
    obtain ⟨h, rfl⟩ := (hFib p q).mp hpq
    symm
    calc
      _ = ∫ t, a (fiberPoint j β p (h * t)) ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        simp only [fiberPoint, map_mul, mul_assoc, mul_inv_rev, hMul]
      _ = _ := integral_mul_left_eq_self (fun k => a (fiberPoint j β p k)) h
  choose s hSection using hs
  have hs : Surjective π := fun x => ⟨s x, hSection x⟩
  let f (a : SchwartzBruhat (G × Y)) (x : X) : ℂ := I a (s x)
  have hfiber (a : SchwartzBruhat (G × Y)) (p : G × Y) : f a (π p) = I a p :=
    hEq a _ _ (hSection (π p))
  have hloc (a : SchwartzBruhat (G × Y)) : IsLocallyConstant (f a) := by
    intro U
    have he : f a ⁻¹' U = π '' (I a ⁻¹' U) := by
      ext x
      constructor
      · intro hx
        exact ⟨s x, hx, hSection x⟩
      · rintro ⟨p, hp, rfl⟩
        change f a (π p) ∈ U
        rwa [hfiber]
    rw [he]
    exact ho _ ((locallyConstant_fiber_average j β μ hj hβ a) U)
  have hcomp (a : SchwartzBruhat (G × Y)) : HasCompactSupport (f a) := by
    apply HasCompactSupport.of_support_subset_isCompact ((isCompact_support a).image hπ)
    intro x hx
    by_contra h
    apply hx
    change (∫ t, a (fiberPoint j β (s x) t) ∂μ) = 0
    have hz (t : H) : a (fiberPoint j β (s x) t) = 0 := by
      by_contra ht
      apply h
      have hp : π (s x) = π (fiberPoint j β (s x) t) :=
        (hFib _ _).mpr ⟨t, rfl⟩
      exact ⟨fiberPoint j β (s x) t, ht, hp.symm.trans (hSection x)⟩
    simp [hz]
  let P : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat X :=
    { toFun a := ⟨f a, hloc a, hcomp a⟩
      map_add' a b := by
        apply Hecke.TestFunction.ext
        intro x
        exact integral_add (hInt a (s x)) (hInt b (s x))
      map_smul' c a := by
        apply Hecke.TestFunction.ext
        intro x
        exact integral_const_mul c _ }
  have hP (a : SchwartzBruhat (G × Y)) (p : G × Y) : P a (π p) = I a p := hfiber a p
  refine ⟨P, ?_, fun a g y => hP a (g, y)⟩
  have hpos (x : X) : ∃ a : SchwartzBruhat (G × Y),
      (∀ y, 0 ≤ (P a y).re) ∧ 0 < (P a x).re := by
    obtain ⟨p, rfl⟩ := hs x
    obtain ⟨K, hKc, hK, hpK, -⟩ := exists_compact_clopen (univ_mem : Set.univ ∈ 𝓝 p)
    let a := characteristic hK hKc
    let C (q : G × Y) := (fiberPoint j β q) ⁻¹' K
    have hC (q : G × Y) : IsOpen (C q) := hK.2.preimage
      ((continuous_fiberPoint j β hj.continuous hβ).comp (continuous_const.prodMk continuous_id))
    have hrepr (q : G × Y) : (fun h => a (fiberPoint j β q h)) = (C q).indicator (fun _ => 1) := by
      funext h
      by_cases hh : fiberPoint j β q h ∈ K
      · rw [characteristic_apply, indicator_of_mem hh, indicator_of_mem (show h ∈ C q from hh)]
      · rw [characteristic_apply, indicator_of_notMem hh, indicator_of_notMem (show h ∉ C q from hh)]
    have hm (q : G × Y) : (P a (π q)).re = (μ (C q)).toReal := by
      rw [hP]
      change (∫ t, a (fiberPoint j β q t) ∂μ).re = _
      rw [hrepr, integral_indicator_const _ (hC q).measurableSet]
      simp [Measure.real]
    have hcfin : μ (C p) ≠ ⊤ := by
      have hi := hInt a p
      rw [hrepr, integrable_indicator_iff (hC p).measurableSet, integrableOn_const_iff] at hi
      exact (hi.resolve_left (by simp)).ne
    have hCne : (C p).Nonempty := ⟨1, by
      change fiberPoint j β p 1 ∈ K
      simpa only [fiberPoint, map_one, mul_one, inv_one, hOne, Prod.eta] using hpK⟩
    refine ⟨a, fun y => ?_, ?_⟩
    · obtain ⟨q, rfl⟩ := hs y
      rw [hm]
      exact ENNReal.toReal_nonneg
    · rw [hm]
      exact ENNReal.toReal_pos ((hC p).measure_ne_zero μ hCne) hcfin
  intro b
  let K := support (b : X → ℂ)
  choose a ha hp using fun x : K => hpos x.val
  let U (x : K) := {y : X | 0 < (P (a x) y).re}
  have hU (x : K) : IsOpen (U x) := isOpen_lt continuous_const
    (Complex.continuous_re.comp (P (a x)).continuous)
  have hKU : K ⊆ ⋃ x : K, U x := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hp ⟨x, hx⟩⟩
  obtain ⟨t, ht⟩ := (isCompact_support b).elim_finite_subcover U hU hKU
  let a₀ : SchwartzBruhat (G × Y) := ∑ x ∈ t, a x
  have ha₀ (x : X) (hx : x ∈ K) : P a₀ x ≠ 0 := by
    obtain ⟨i, hi, hix⟩ := mem_iUnion₂.mp (ht hx)
    have hpos : 0 < (P a₀ x).re := by
      change 0 < (P (∑ i ∈ t, a i) x).re
      rw [_root_.map_sum]
      simp only [Submodule.coe_sum, Finset.sum_apply, Complex.re_sum]
      exact Finset.sum_pos' (fun i _ => ha i x) ⟨i, hi, hix⟩
    exact fun h => hpos.ne' (by simp [h])
  let r (x : X) := b x / P a₀ x
  have hr : IsLocallyConstant r := b.locallyConstant.comp₂ (P a₀).locallyConstant (· / ·)
  let a' : SchwartzBruhat (G × Y) :=
    ⟨fun p => r (π p) * a₀ p,
      (hr.comp_continuous hπ).comp₂ a₀.locallyConstant (· * ·), a₀.hasCompactSupport.mul_left⟩
  refine ⟨a', Hecke.TestFunction.ext fun x => ?_⟩
  obtain ⟨p, rfl⟩ := hs x
  have hconst (h : H) : π (fiberPoint j β p h) = π p :=
    ((hFib _ _).mpr ⟨h, rfl⟩).symm
  rw [hP]
  change (∫ h, r (π (fiberPoint j β p h)) * a₀ (fiberPoint j β p h) ∂μ) = _
  simp only [hconst, integral_const_mul]
  change r (π p) * I a₀ p = b (π p)
  rw [← hP]
  by_cases hx : π p ∈ K
  · exact div_mul_cancel₀ _ (ha₀ _ hx)
  · have hb : b (π p) = 0 := not_not.mp hx
    simp [r, hb]

end PrincipalAveraging

/-- Averaging along the principal fibers of an open product map gives all target tests. -/
def PrincipalProductAveragingStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (H : Type v) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    (Y : Type w) [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    (X : Type z) [TopologicalSpace X] [T2Space X]
    (j : H →* G), IsClosedEmbedding j →
    ∀ (β : H → Y ≃ₜ Y), Continuous (fun p : H × Y => β p.1 p.2) →
    (∀ y, β 1 y = y) → (∀ a b y, β (a * b) y = β a (β b y)) →
    ∀ (π : G × Y → X), Continuous π → IsOpenMap π → Surjective π →
    (∀ p q, π p = π q ↔ ∃ h : H, q = (p.1 * j h, β h⁻¹ p.2)) →
    ∀ (μ : Measure H) [μ.IsHaarMeasure],
      ∃ P : SchwartzBruhat (G × Y) →ₗ[ℂ] SchwartzBruhat X, Surjective P ∧
        ∀ a (g : G) (y : Y), P a (π (g, y)) = ∫ h, a (g * j h, β h⁻¹ y) ∂μ

theorem principalProductAveraging : PrincipalProductAveragingStatement.{u, v, w, z} := by
  intro G _ _ _ _ _ _ H _ _ _ _ _ Y _ _ _ _ X _ _ j hj β hβ hOne hMul π hπ ho hs hFib μ _
  exact exists_principalProductAveraging j hj β hβ hOne hMul π hπ ho hs hFib μ

end Langlands.HarmonicAnalysis.SchwartzBruhat
