import Langlands.Stabilization.Ordinary.Spectral.LeviForms
import Langlands.Stabilization.Ordinary.Spectral.MultiplierShift

/-! # Proper Levi expansions for shifted auxiliary multipliers -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3000
set_option maxHeartbeats 800000

open Filter
open scoped ComplexConjugate NNReal

namespace Langlands.Stabilization.Ordinary.Spectral.Multiplier.Shift

variable {V W V' W' : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [Group W']
  {ρ : W →* V ≃ₗᵢ[ℝ] V} {σ : W' →* V' ≃ₗᵢ[ℝ] V'} (S : Shift ρ σ) {r : ℝ}
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Pull back the base and embed imaginary directions using the same isometry. -/
def leviFamily (M : LeviFamily σ r Y) : LeviFamily ρ r Y where
  base := S.back M.base
  bound v := by
    obtain ⟨x, rfl⟩ := S.e.surjective v
    rw [S.back_apply, Complex.sub_re, S.imaginary, sub_zero, S.e.norm_map]
    exact M.bound x
  u := S.e.toContinuousLinearEquiv.toContinuousLinearMap.comp M.u
  inj := S.e.injective.comp M.inj
  symmetry := by
    obtain ⟨w, hw, hfix⟩ := M.symmetry
    obtain ⟨u, hu⟩ := S.action w
    refine ⟨u, fun v => ?_, fun y => ?_⟩
    · obtain ⟨x, rfl⟩ := S.e.surjective v
      have he : conj (S.η x) = -S.η x := by apply Complex.ext <;> simp [S.imaginary]
      rw [← hu, S.back_apply, S.back_apply, hw, S.fixed, map_sub, he]
      ring
    · change ρ u (S.e (M.u y)) = S.e (M.u y)
      rw [← hu, hfix]

theorem leviFamily_point (M : LeviFamily σ r Y) (y : Y) :
    ((S.leviFamily M).point y).z = S.back (M.point y).z := by
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨x, rfl⟩ := S.e.surjective v
  change S.back M.base (S.e x) + twist (S.e (M.u y)) (S.e x) =
    S.back (M.base + twist (M.u y)) (S.e x)
  rw [S.back_apply, S.back_apply, add_apply, twist_apply, twist_apply,
    S.e.inner_map_map]
  ring

def leviTerm (T : LeviTerm σ r) : LeviTerm ρ r where
  Y := T.Y
  family := S.leviFamily T.family
  I := T.I
  s := T.s
  c := T.c
  F := T.F

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  [FiniteDimensional ℝ V'] [MeasurableSpace V'] [BorelSpace V']

theorem leviTerm_value (T : LeviTerm σ r) (g : V → ℂ) :
    (S.leviTerm T).value g = T.value (S.push g) := by
  have he : (S.leviFamily T.family).restriction g = T.family.restriction (S.push g) := by
    funext y
    rw [LeviFamily.restriction, LeviFamily.restriction, S.leviFamily_point, S.transform]
  change (S.leviFamily T.family).atZero T.s T.c (fun i => T.F i) g = _
  unfold LeviTerm.value LeviFamily.atZero
  rw [he]

def translated (D : ℝ → (V' → ℂ) → ℂ) (t : ℝ) (g : V → ℂ) : ℂ :=
  D (t + S.radius) (S.push g)

theorem expansion {D : ℝ → (V' → ℂ) → ℂ} (hd : LeviExpansion σ r D) :
    LeviExpansion ρ r (S.translated D) := by
  intro t
  obtain ⟨J, s, T, hT⟩ := hd ⟨t + S.radius, add_nonneg t.property S.nonneg⟩
  refine ⟨J, s, fun j => S.leviTerm (T j), fun N hN g hg => ?_⟩
  simp only [leviTerm_value]
  exact hT N hN _ (S.bounded hg)

theorem comparison {J : Type*} {U H : J → Type*} [∀ j, NormedAddCommGroup (U j)]
    [∀ j, InnerProductSpace ℝ (U j)] [∀ j, Group (H j)] [∀ j, FiniteDimensional ℝ (U j)]
    [∀ j, MeasurableSpace (U j)] [∀ j, BorelSpace (U j)]
    {τ : ℝ} (hτ : 0 ≤ τ) {B : ℝ → (V → ℂ) → ℂ} (hb : Estimate ρ B)
    (s : Finset J) (c : J → ℂ) {δ : ∀ j, H j →* U j ≃ₗᵢ[ℝ] U j}
    (A : ∀ j, Shift ρ (δ j)) (D : ∀ j, ℝ → (U j → ℂ) → ℂ)
    (he : ∀ j ∈ s, Estimate (δ j) (D j)) (hd : ∀ j ∈ s, LeviExpansion (δ j) r (D j))
    (hz : ∀ N : ℝ, 0 < N → ∀ g, BoundedTest ρ N g →
      HasSum (fun t : ℝ≥0 => B t g - ∑ j ∈ s, c j * (A j).translated (D j) t g) 0) :
    ∀ᶠ r' : ℝ in atTop, ∃ k : ℝ, 0 < k ∧ LeviEstimate ρ r' k τ B := by
  let F (j : J) := (A j).translated (D j)
  have h : LeviExpansion ρ r (fun t g => ∑ j ∈ s, c j * F j t g) :=
    LeviExpansion.combine s (fun j _ => c j) F (fun j hj => (A j).expansion (hd j hj))
      (fun _ => id) fun _ _ _ _ _ => rfl
  apply h.eventually_estimate _ hz hτ
  refine hb.sub (Estimate.sum s (fun j t g => c j * F j t g) ?_)
  intro j hj
  exact ((A j).estimate (B := F j) (he j hj) fun _ _ _ _ _ _ => rfl).scale (c j)

end Langlands.Stabilization.Ordinary.Spectral.Multiplier.Shift
