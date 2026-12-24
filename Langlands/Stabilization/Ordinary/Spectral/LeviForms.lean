import Langlands.Stabilization.Ordinary.Spectral.LeviTruncation

/-! # Proper Levi forms on multipliers at one spectral radius -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open MeasureTheory
open scoped SchwartzMap FourierTransform NNReal

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier

variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {r : ℝ}

def LeviTerm.scale (T : LeviTerm ρ r) (a : ℂ) : LeviTerm ρ r :=
  { T with c := fun i => a * T.c i }

theorem LeviTerm.scale_value (T : LeviTerm ρ r) (a : ℂ) (g : V → ℂ) :
    (T.scale a).value g = a * T.value g := by
  simp only [value, scale, LeviFamily.atZero, Finset.mul_sum, mul_assoc]
  rfl

/-- Functions of the multiplier admitting a finite proper Levi expression
on all bounded tests. Their values off those tests are unrestricted. -/
def leviForms (ρ : W →* V ≃ₗᵢ[ℝ] V) (r : ℝ) : Submodule ℂ ((V → ℂ) → ℂ) where
  carrier := {D | ∃ (J : Type) (s : Finset J) (T : J → LeviTerm ρ r),
    ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → D g = ∑ j ∈ s, (T j).value g}
  zero_mem' := by
    refine ⟨Empty, ∅, Empty.elim, fun _ _ _ _ => ?_⟩
    simp
  add_mem' := by
    rintro D B ⟨J, s, T, hT⟩ ⟨K, t, U, hU⟩
    refine ⟨J ⊕ K, s.disjSum t, Sum.elim T U, fun N hN g hg => ?_⟩
    rw [Pi.add_apply, hT N hN g hg, hU N hN g hg, Finset.sum_disjSum]
    rfl
  smul_mem' := by
    rintro a D ⟨J, s, T, hT⟩
    refine ⟨J, s, fun j => (T j).scale a, fun N hN g hg => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, hT N hN g hg, Finset.mul_sum, LeviTerm.scale_value]

namespace leviForms

theorem congr {B D : (V → ℂ) → ℂ} (hd : D ∈ leviForms ρ r)
    (he : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g → B g = D g) :
    B ∈ leviForms ρ r := by
  obtain ⟨J, s, T, hT⟩ := hd
  exact ⟨J, s, T, fun N hN g hg => (he N hN g hg).trans (hT N hN g hg)⟩

variable {Y : Type} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y] [Nontrivial Y] (M : LeviFamily ρ r Y)

theorem integral (D : 𝓢(Y, ℂ)) :
    (fun g => ∫ y, D y * M.restriction g y) ∈ leviForms ρ r := by
  let T : LeviTerm ρ r :=
    { Y := Y, family := M, I := Unit, s := {()}, c := fun _ => 1, F := fun _ => 𝓕 D }
  refine ⟨Unit, {()}, fun _ => T, fun N _ g hg => ?_⟩
  rw [Finset.sum_singleton]
  apply Eq.symm
  apply M.atZero_eq _ _ _ D _ hg
  intro β
  have h := integral_heightDensity {()} (fun _ => 1) (fun _ => 𝓕 D) β
  rw [show heightDensity {()} (fun _ => 1) (fun _ => 𝓕 D) = D by
    simp only [heightDensity, Finset.sum_singleton, one_smul,
      FourierTransform.fourierInv_fourier_eq]] at h
  exact h

theorem atZero {I : Type*} (s : Finset I) (c : I → ℂ) (F : I → Y → ℂ)
    (h : ∃ D : 𝓢(Y, ℂ), ∀ β : 𝓢(Y, ℂ),
      ∑ i ∈ s, c i * ∫ y, F i (-y) * 𝓕 β y = ∫ y, D y * β y) :
    M.atZero s c F ∈ leviForms ρ r := by
  obtain ⟨D, hD⟩ := h
  exact congr (integral M D) fun _ _ _ hg => M.atZero_eq s c F D hD hg

theorem lattice {I E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {L : J → Submodule ℤ E} [∀ j, DiscreteTopology (L j)]
    (s : Finset I) (t : Finset J) (c : I → ℂ) (P : J → E →L[ℝ] E) (v : Y →ₗᵢ[ℝ] E)
    (g : I → J → 𝓢(E, ℂ)) (b : I → ∀ j, L j → ℂ) (hb : ∀ i ∈ s, ∀ j, Rapid (b i j)) :
    M.atZero s c (fun i y => ∑ j ∈ t, ∑' z : L j, b i j z * g i j (v y - P j z))
      ∈ leviForms ρ r :=
  atZero M s c _ (exists_heightDensity_of_lattice s t c P v g b hb)

end leviForms

theorem LeviExpansion.combine {J : Type*} (s : Finset J) (c : J → ℝ → ℂ)
    (D : J → ℝ → (V → ℂ) → ℂ) (h : ∀ j ∈ s, LeviExpansion ρ r (D j))
    (p : J → ℝ≥0 → ℝ≥0) {B : ℝ → (V → ℂ) → ℂ}
    (he : ∀ t : ℝ≥0, ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
      B t g = ∑ j ∈ s, c j t * D j (p j t) g) : LeviExpansion ρ r B := by
  intro t
  have hm : (∑ j ∈ s, c j t • D j (p j t)) ∈ leviForms ρ r :=
    Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (h j hj (p j t))
  apply leviForms.congr hm
  intro N hN g hg
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using he t N hN g hg

end Langlands.Stabilization.Ordinary.Spectral.Multiplier
