import Langlands.Representation.RealReductive.Vogan.CohomologicalInduction
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Recovering an invariant subspace from separating weight coordinates -/
set_option autoImplicit false
noncomputable section
namespace Langlands.Archimedean.HarishChandraPair

variable {V ι : Type*} [AddCommGroup V] [Module ℂ V]
  (H : Module.End ℂ V) (φ : ι → V →ₗ[ℂ] ℂ) (μ : ι → ℂ)
  (hμ : Function.Injective μ) (he : ∀ i x, φ i (H x) = μ i * φ i x)
  (hf : ∀ x : V, ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧ x ∈ D ∧ ∀ y ∈ D, H y ∈ D)

include hμ he hf in
theorem finite_weight_coordinates (x : V) : Set.Finite {i | φ i x ≠ 0} := by
  obtain ⟨D,hD,hx,hs⟩ := hf x
  let T := H.restrict (p := D) hs
  refine ((Module.End.finite_hasEigenvalue T.dualMap).preimage hμ.injOn).subset ?_
  intro i hi
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := (φ i).comp D.subtype)
  constructor
  · apply Module.End.mem_eigenspace_iff.mpr
    ext y
    exact he i y
  · intro h
    exact hi (LinearMap.congr_fun h ⟨x,hx⟩)

variable (U : Submodule ℂ V) (hu : ∀ x ∈ U, H x ∈ U)

include hμ he hu in
private theorem isolate_coordinate (i : ι) (a : ℂ) (y : V) (hy : y ∈ U) (hyi : φ i y = a)
    (s : Finset ι) (hs : ∀ j, j ≠ i → φ j y ≠ 0 → j ∈ s) :
    ∃ z ∈ U, φ i z = a ∧ ∀ j, j ≠ i → φ j z = 0 := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty =>
    exact ⟨y,hy,hyi,fun j hj => Classical.byContradiction fun h => Finset.notMem_empty j (hs j hj h)⟩
  | @insert j s _ ih =>
    by_cases h : j = i
    · exact ih y hy hyi fun l hl h' => (Finset.mem_insert.mp (hs l hl h')).resolve_left (by grind)
    let z := (μ i - μ j)⁻¹ • (H y - μ j • y)
    have hz (l) : φ l z = (μ i - μ j)⁻¹ * ((μ l - μ j) * φ l y) := by
      simp only [z,map_smul,map_sub,he,smul_eq_mul,sub_mul]
    refine ih z (U.smul_mem _ (U.sub_mem (hu y hy) (U.smul_mem _ hy))) ?_ ?_
    · rw [hz, inv_mul_cancel_left₀ (sub_ne_zero.mpr (hμ.ne (Ne.symm h))), hyi]
    · intro l hl hn
      rw [hz] at hn
      have hlj : l ≠ j := by rintro rfl; simp at hn
      exact (Finset.mem_insert.mp (hs l hl (by intro h0; simp [h0] at hn))).resolve_left hlj

/-- A stable subspace of a locally finite operator is determined by the
coordinates it sees when the coordinates separate points and have distinct weights. -/
def LocallyFiniteCoordinates : Prop :=
  Function.Injective μ → (∀ i x, φ i (H x) = μ i * φ i x) →
  (∀ x : V, ∃ D : Submodule ℂ V, FiniteDimensional ℂ D ∧ x ∈ D ∧ ∀ y ∈ D, H y ∈ D) →
  (∀ x, (∀ i, φ i x = 0) → x = 0) →
  (∀ x ∈ U, H x ∈ U) → (∀ i, ∃ x ∈ U, φ i x ≠ 0) → U = ⊤

theorem locallyFiniteCoordinates : LocallyFiniteCoordinates H φ μ U := by
  classical
  intro hμ he hf hinj hu ha
  suffices h : ∀ (s : Finset ι) (x : V), (∀ i, φ i x ≠ 0 → i ∈ s) → x ∈ U by
    exact top_unique fun x _ => h (finite_weight_coordinates H φ μ hμ he hf x).toFinset x
      fun i hi => by simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using hi
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro x hx
    rw [hinj x fun i => Classical.byContradiction fun hn => Finset.notMem_empty i (hx i hn)]
    exact U.zero_mem
  | @insert i s _ ih =>
    intro x hx
    obtain ⟨y,hy,hn⟩ := ha i
    let z := (φ i x / φ i y) • y
    have hz : φ i z = φ i x := by unfold z; rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hn]
    obtain ⟨t,ht,h1,h2⟩ := isolate_coordinate H φ μ hμ he U hu i (φ i x) z (U.smul_mem _ hy) hz
      (finite_weight_coordinates H φ μ hμ he hf z).toFinset (fun j _ h => by simpa only [Set.Finite.mem_toFinset,Set.mem_ofPred_eq] using h)
    refine (U.sub_mem_iff_left ht).mp (ih (x - t) ?_)
    intro j hj
    rw [map_sub] at hj
    have hji : j ≠ i := by rintro rfl; simp [h1] at hj
    rw [h2 j hji,sub_zero] at hj
    exact (Finset.mem_insert.mp (hx j hj)).resolve_left hji

#check LocallyFiniteCoordinates
end Langlands.Archimedean.HarishChandraPair
