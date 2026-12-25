import Langlands.Endoscopy.Archimedean.WeylTruncation

/-! # Realization of spectral type truncations by tests -/

namespace Langlands.Endoscopy.Archimedean.PW

namespace Levi

variable {L : Type*} {I : L → Type*} (P : ∀ a, Data (I a)) {X : Type*} (μ : ∀ a, I a → X)

theorem values_injective : Function.Injective (values P) := by
  intro f g h
  funext a
  apply (P a).read_injective
  funext i z
  exact congrFun h ⟨a, i, z⟩

theorem values_project_mem {s : Set X} (f : Families P) (y : Point P)
    (h : label P μ y ∈ s) :
    values P (project P μ s f) y = values P f y :=
  congrFun ((P y.1).read_project_of_mem (s := μ y.1 ⁻¹' s) (i := y.2.1) h (f y.1)) y.2.2

theorem values_project_notMem {s : Set X} (f : Families P) (y : Point P)
    (h : label P μ y ∉ s) :
    values P (project P μ s f) y = 0 :=
  congrFun ((P y.1).read_project_of_notMem (s := μ y.1 ⁻¹' s) (i := y.2.1) h (f y.1)) y.2.2

end Levi

open Levi

theorem weylTruncation : WeylTruncationStatement := by
  classical
  intro L I P X μ W _ ρ rows
  have comm (s : Set X) (σ : W) (f : Families P) :
      project P μ s (ρ σ f) = ρ σ (project P μ s f) := by
    apply values_injective P
    funext y
    obtain ⟨c, hc, eq⟩ := rows σ y
    by_cases hy : label P μ y ∈ s
    · rw [values_project_mem P μ _ y hy, eq, eq]
      refine Finset.sum_congr rfl fun z hz => ?_
      rw [values_project_mem P μ f z (show label P μ z ∈ s by rwa [hc z hz])]
    · rw [values_project_notMem P μ _ y hy, eq]
      symm
      refine Finset.sum_eq_zero fun z hz => ?_
      rw [values_project_notMem P μ f z (show label P μ z ∉ s by rwa [hc z hz]), mul_zero]
  have inv (s : Set X) (f : Families P) (hf : f ∈ fixed P ρ) :
      project P μ s f ∈ fixed P ρ := by
    intro σ
    rw [← comm, (mem_fixed P ρ).mp hf σ]
  refine ⟨comm, ?_, fun s => ⟨(project P μ s).restrict (inv s), fun _ => rfl⟩, ?_⟩
  · intro s f
    apply values_injective P
    funext y
    by_cases hy : label P μ y ∈ s
    · exact values_project_mem P μ _ _ hy
    · rw [values_project_notMem P μ _ y hy, values_project_notMem P μ _ y hy]
  intro V _ _ Φ hr s f
  change Finset X at s
  have him : project P μ (s : Set X) (Φ f) ∈ LinearMap.range Φ := by
    rw [hr]
    exact inv _ _ (by rw [← hr]; exact ⟨f, rfl⟩)
  obtain ⟨g, hg⟩ := him
  refine ⟨g, ?_, ?_⟩
  · intro y hy
    change values P (Φ g) y = values P (Φ f) y
    rw [hg]
    exact values_project_mem P μ _ _ hy
  · intro y hy
    change values P (Φ g) y = 0
    rw [hg]
    exact values_project_notMem P μ _ _ hy

end Langlands.Endoscopy.Archimedean.PW
