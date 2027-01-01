import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.LocallyFinite
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! # Compactly supported interpolation on a locally finite family of orbits -/

noncomputable section
open MeasureTheory Set

namespace Langlands.Endoscopy.EllipticSL2
set_option autoImplicit false

variable {X ι : Type*} [TopologicalSpace X] {Y : ι → Type*}
  [∀ i, TopologicalSpace (Y i)] [∀ i, MeasurableSpace (Y i)]

/-- Disjoint closed orbits with locally finite images and full-support measures.
The spaces parametrizing the different orbits may be different quotients. -/
structure ClosedOrbits (π : ∀ i, Y i → X) (ν : ∀ i, Measure (Y i)) : Prop where
  embedding : ∀ i, Topology.IsClosedEmbedding (π i)
  separate : ∀ i j x y, π i x = π j y → i = j
  locallyFinite : LocallyFinite (fun i => range (π i))
  positive : ∀ i, (ν i).IsOpenPosMeasure
  finite : ∀ i, IsFiniteMeasureOnCompacts (ν i)

namespace ClosedOrbits

variable {π : ∀ i, Y i → X} {ν : ∀ i, Measure (Y i)} (D : ClosedOrbits π ν)
  [T2Space X] [LocallyCompactSpace X] [∀ i, BorelSpace (Y i)]

include D

/-- Normalize a nonnegative bump by its mass on one orbit. -/
private theorem single {U : Set X} (hU : IsOpen U) (i : ι) (x : Y i) (hx : π i x ∈ U)
    (c : ℂ) :
    ∃ f : X → ℂ, Continuous f ∧ HasCompactSupport f ∧ Function.support f ⊆ U ∧
      (∫ y, f (π i y) ∂ν i) = c ∧ ∀ j, j ≠ i → ∀ y, f (π j y) = 0 := by
  let Z := ⋃ j : {j // j ≠ i}, range (π j.val)
  have hc : IsClosed Z :=
    (D.locallyFinite.comp_injective (Subtype.val_injective (p := fun j => j ≠ i))).isClosed_iUnion
      fun j => (D.embedding j.val).isClosed_range
  have hZ : π i x ∉ Z := by
    intro hz
    obtain ⟨j, y, hy⟩ := mem_iUnion.mp hz
    exact j.property (D.separate _ _ _ _ hy)
  obtain ⟨b, hb, hb0, hbc, hbn⟩ :=
    exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := π i x))
      (hU.isClosed_compl.union hc) (disjoint_singleton_left.mpr (by simp [hx, hZ]))
  let := D.positive i
  let := D.finite i
  have hcont := b.continuous.comp (D.embedding i).continuous
  have hpos : 0 < ∫ y, b (π i y) ∂ν i :=
    integral_pos_of_integrable_nonneg_nonzero hcont
      (hcont.integrable_of_hasCompactSupport (hbc.comp_isClosedEmbedding (D.embedding i)))
      (fun y => (hbn _).1) (x := x) (by
        rw [show b (π i x) = 1 from hb (mem_singleton _)]
        exact one_ne_zero)
  let a : ℂ := c / (↑(∫ y, b (π i y) ∂ν i) : ℂ)
  refine ⟨fun u => a * (b u : ℂ), continuous_const.mul (Complex.continuous_ofReal.comp b.continuous),
    hbc.comp_left (g := fun t : ℝ => a * (t : ℂ)) (by simp), ?_, ?_, ?_⟩
  · intro u hu
    by_contra h
    have hz : b u = 0 := hb0 (Or.inl h)
    exact hu (by simp [hz])
  · rw [integral_const_mul, integral_complex_ofReal]
    exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')
  · intro j hj y
    have hz : b (π j y) = 0 := hb0 (Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, y, rfl⟩))
    simp [hz]

/-- A compactly supported continuous test inside `U` realizes exactly the finite
tables whose nonzero entries correspond to orbits meeting `U`. -/
theorem exists_test_iff {U : Set X} (hU : IsOpen U) (w : ι → ℂ) :
    (∃ f : X → ℂ, Continuous f ∧ HasCompactSupport f ∧ Function.support f ⊆ U ∧
      ∀ i, (∫ y, f (π i y) ∂ν i) = w i) ↔
    (Function.support w).Finite ∧ ∀ i, w i ≠ 0 → ∃ y, π i y ∈ U := by
  classical
  constructor
  · rintro ⟨f, -, hfc, hU', hf⟩
    have hit (i : ι) (hi : w i ≠ 0) : ∃ y, π i y ∈ Function.support f := by
      by_contra! hn
      apply hi
      rw [← hf, show (fun y => f (π i y)) = 0 from funext fun y =>
        Function.notMem_support.mp (hn y)]
      exact integral_zero _ _
    refine ⟨(D.locallyFinite.finite_nonempty_inter_compact hfc.isCompact).subset ?_, ?_⟩
    · intro i hi
      obtain ⟨y, hy⟩ := hit i hi
      exact ⟨π i y, ⟨y, rfl⟩, subset_tsupport f hy⟩
    · intro i hi
      obtain ⟨y, hy⟩ := hit i hi
      exact ⟨y, hU' hy⟩
  · rintro ⟨hw, hit⟩
    let := hw.fintype
    choose x hx using fun i : Function.support w => hit i.val i.property
    choose b hb hc hu hv hz using fun i : Function.support w =>
      D.single hU i.val (x i) (hx i) (w i.val)
    let f (u : X) := ∑ i, b i u
    have hs (u : X) (h : u ∈ Function.support f) : ∃ i, u ∈ Function.support (b i) := by
      by_contra! hn
      exact h (Finset.sum_eq_zero fun i _ => Function.notMem_support.mp (hn i))
    refine ⟨f, continuous_finsetSum _ (fun i _ => hb i),
      HasCompactSupport.of_support_subset_isCompact
        (isCompact_iUnion fun i => (hc i).isCompact) ?_, ?_, ?_⟩
    · intro u h
      obtain ⟨i, hi⟩ := hs u h
      exact mem_iUnion.mpr ⟨i, subset_tsupport _ hi⟩
    · intro u h
      obtain ⟨i, hi⟩ := hs u h
      exact hu i hi
    · intro j
      by_cases hj : w j = 0
      · have he (y : Y j) : f (π j y) = 0 := by
          apply Finset.sum_eq_zero
          intro i _
          exact hz i j (fun e => i.property (e ▸ hj)) y
        simp only [he, integral_zero, hj]
      · let k : Function.support w := ⟨j, hj⟩
        have he (y : Y j) : f (π j y) = b k (π j y) := by
          apply Finset.sum_eq_single_of_mem k (Finset.mem_univ k)
          exact fun i _ hi => hz i j (fun e => hi (Subtype.ext e.symm)) y
        simp only [he]
        exact hv k

end ClosedOrbits
end Langlands.Endoscopy.EllipticSL2
