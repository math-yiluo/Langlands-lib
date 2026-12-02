import Langlands.Representation.Character.FiniteFamilyProof
import Langlands.Representation.Character.WeightedTest

/-!
# Linear independence of the distinct characters of a finite family

For a finite family of irreducible admissible representations of a totally disconnected
locally compact group, the distinct distribution characters that occur in the family are
linearly independent, as functions on the test functions. See the paired Markdown.
-/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis

namespace Langlands.Character

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]

/-- **The distinct characters of a finite family are linearly independent.** Let `ρ k`, for
`k` in a finite type, be irreducible admissible representations of `G` and `μ` a regular Haar
measure. The distinct distribution characters `Θ_{ρ k}` (the range of `k ↦ Θ_{ρ k}`) are
linearly independent as functions on `SchwartzBruhat G`. -/
theorem linearIndependent_range_distribution (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {K : Type*} [Finite K] (V : K → Type) [∀ k, AddCommGroup (V k)] [∀ k, Module ℂ (V k)]
    (ρ : ∀ k, Representation ℂ G (V k)) (hρ : ∀ k, IsAdmissible (ρ k))
    (hirr : ∀ k, (ρ k).IsIrreducible) :
    LinearIndependent ℂ (fun γ : Set.range (fun k => distribution μ (ρ k) (hρ k)) =>
      ((γ : Distribution G) : SchwartzBruhat G → ℂ)) := by
  classical
  let Θ : K → Distribution G := fun k => distribution μ (ρ k) (hρ k)
  have : Finite (Set.range Θ) := Set.finite_range Θ |>.to_subtype
  obtain ⟨r, ⟨eq⟩⟩ := Finite.exists_equiv_fin (Set.range Θ)
  let rep : Set.range Θ → K := fun γ => γ.2.choose
  have hrep : ∀ γ, Θ (rep γ) = γ := fun γ => γ.2.choose_spec
  let A : Fin r → SmoothRep.{0, 0, 0} ℂ G := fun i =>
    SmoothRep.of (ρ (rep (eq.symm i))) (hρ (rep (eq.symm i))).1
  have hA : ∀ i, (A i).IsAdmissible := fun i => hρ (rep (eq.symm i))
  have hAirr : ∀ i, (A i).IsIrreducible := fun i => hirr (rep (eq.symm i))
  have hne : Pairwise (fun i j =>
      ¬ Nonempty ((A i).representation.Equiv (A j).representation)) := by
    intro i j hij ⟨E⟩
    apply hij
    apply eq.symm.injective
    apply Subtype.ext
    rw [← hrep (eq.symm i), ← hrep (eq.symm j)]
    exact distribution_eq_of_equiv μ (hA i) (hA j) E
  have hlin := finiteFamilyLinearIndependence G μ r A hA hAirr hne
  have hlin' : LinearIndependent ℂ (fun γ : Set.range Θ => (γ : Distribution G)) := by
    have hfun : (fun γ : Set.range Θ => (γ : Distribution G)) ∘ eq.symm =
        fun i => distribution μ (A i).representation (hA i) :=
      funext fun i => (hrep (eq.symm i)).symm
    rw [← linearIndependent_equiv eq.symm, hfun]
    exact hlin
  exact hlin'.map' (LinearMap.ltoFun ℂ (SchwartzBruhat G) ℂ ℂ)
    (LinearMap.ker_eq_bot.mpr fun _ _ h => LinearMap.ext (congrFun h))

/-- **The distinct characters of two finite families are linearly independent.** The version
of `linearIndependent_range_distribution` for the disjoint union of two families. -/
theorem linearIndependent_range_distribution_sum (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {K₁ K₂ : Type*} [Finite K₁] [Finite K₂]
    (V₁ : K₁ → Type) [∀ k, AddCommGroup (V₁ k)] [∀ k, Module ℂ (V₁ k)]
    (ρ₁ : ∀ k, Representation ℂ G (V₁ k)) (hρ₁ : ∀ k, IsAdmissible (ρ₁ k))
    (hirr₁ : ∀ k, (ρ₁ k).IsIrreducible)
    (V₂ : K₂ → Type) [∀ k, AddCommGroup (V₂ k)] [∀ k, Module ℂ (V₂ k)]
    (ρ₂ : ∀ k, Representation ℂ G (V₂ k)) (hρ₂ : ∀ k, IsAdmissible (ρ₂ k))
    (hirr₂ : ∀ k, (ρ₂ k).IsIrreducible) :
    LinearIndependent ℂ (fun γ : Set.range (Sum.elim
        (fun k => distribution μ (ρ₁ k) (hρ₁ k)) (fun k => distribution μ (ρ₂ k) (hρ₂ k))) =>
      ((γ : Distribution G) : SchwartzBruhat G → ℂ)) := by
  let V : K₁ ⊕ K₂ → Type := Sum.elim V₁ V₂
  let iA : ∀ k, AddCommGroup (V k) := fun k => match k with
    | .inl k => (inferInstance : AddCommGroup (V₁ k))
    | .inr k => (inferInstance : AddCommGroup (V₂ k))
  let iM : ∀ k, Module ℂ (V k) := fun k => match k with
    | .inl k => (inferInstance : Module ℂ (V₁ k))
    | .inr k => (inferInstance : Module ℂ (V₂ k))
  let ρ : ∀ k, Representation ℂ G (V k) := fun k => match k with
    | .inl k => ρ₁ k
    | .inr k => ρ₂ k
  have hρ : ∀ k, IsAdmissible (ρ k) := fun k => match k with
    | .inl k => hρ₁ k
    | .inr k => hρ₂ k
  have hirr : ∀ k, (ρ k).IsIrreducible := fun k => match k with
    | .inl k => hirr₁ k
    | .inr k => hirr₂ k
  have hfun : Sum.elim (fun k => distribution μ (ρ₁ k) (hρ₁ k))
      (fun k => distribution μ (ρ₂ k) (hρ₂ k)) = fun k => distribution μ (ρ k) (hρ k) := by
    funext k
    cases k <;> rfl
  rw [hfun]
  exact linearIndependent_range_distribution μ V ρ hρ hirr

end Langlands.Character
