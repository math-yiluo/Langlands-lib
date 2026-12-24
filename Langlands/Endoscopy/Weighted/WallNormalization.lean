import Langlands.Endoscopy.Weighted.RootRefinement
import Langlands.Endoscopy.Weighted.GradedOrder

/-! # The adjacent wall coefficient from the extremal orbit limit -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Endoscopy.Weighted.Unramified
open RankOne

universe t u e f v

/-- Coefficients defined by exact restriction of the split recursion, with
Arthur vectors compared using a common splitting field `L`. -/
def DescendedCoefficients (L : Type v) [Field L] [TopologicalSpace L]
    (W : Type f) [AddCommGroup W] [Module ℝ W]
    {A J : Type} [Fintype J] (s : A → J)
    {V : Type e} [AddCommGroup V] [Module ℝ V] (ρ₀ : A → V) (x : J → V) : Prop :=
  ∃ (B K : Type) (_ : Fintype B) (_ : Fintype K) (D : RootMultiples B K)
    (p : B → A) (q : K → J) (π : W →ₗ[ℝ] V) (Y ρ : B → W),
    D.Expansion Y ρ ∧ (∀ b, s (p b) = q (D.ray b)) ∧
    PoleComparison L q x (π ∘ Y ∘ D.indiv) ∧ ρ₀ = rootSum p (π ∘ ρ)

/-- In coordinates at a fixed unipotent representative, displacement gives
the radical parameter. Moving the representative acts on the vector by
a fixed invertible linear map for each orbit point. -/
def GradedOrbit {F : Type t} [Field F] [TopologicalSpace F]
    {n : ℕ} (D : GradedLaw F n) {κ : Type} (f : κ → MvPolynomial (Fin n) F)
    {Z : Type u} (w : Z → F → κ → F) : Prop :=
  ∃ (z : Z → Fin n → F) (T : Z → (κ → F) ≃ₗ[F] (κ → F)),
    Function.Surjective z ∧ (∀ p, Continuous (T p)) ∧
    ∀ p, ∀ᶠ a in 𝓝[≠] (1 : F), ∃ b, D.Δ (a - 1) b = z p ∧
      w p a = T p (fun j => MvPolynomial.eval b (f j))

/-- Arthur's criterion using the symmetric character factor and a
nonzero specialization somewhere on the orbit. -/
def OrbitOrder {F : Type t} [Field F] [TopologicalSpace F]
    {Z : Type u} {κ : Type} (w : Z → F → κ → F) (k : ℕ) : Prop :=
  ∃ l : Z → κ → F, (∃ p, l p ≠ 0) ∧
    ∀ p, Tendsto (fun a => (a - a⁻¹) ^ k • w p a) (𝓝[≠] (1 : F)) (𝓝 (l p))

/-- The pole order is characterized by the orbit limit. On an adjacent
wall this gives the normalization of the sum of all entering coefficients. -/
def WallNormalizationStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {n : ℕ} (D : GradedLaw F n) {κ : Type} [Fintype κ] (f : κ → MvPolynomial (Fin n) F)
    {Z : Type u} (w : Z → F → κ → F),
    (∃ j, MvPolynomial.eval 0 (f j) ≠ 0) → GradedOrbit D f w →
    (∀ k, OrbitOrder w k ↔ k = D.poleOrder f) ∧
    ∀ {L : Type v} [Field L] [ValuativeRel L] [TopologicalSpace L]
      [IsNonarchimedeanLocalField L] [CharZero L]
      {W : Type f} [AddCommGroup W] [Module ℝ W]
      {A J : Type} [Fintype A] [Fintype J] (s : A → J)
      {V : Type e} [AddCommGroup V] [Module ℝ V] (ρ₀ : A → V) (x : J → V)
      (j : J) (y : V) (wt : V →ₗ[ℝ] ℝ), DescendedCoefficients L W s ρ₀ x →
      wt y ≠ 0 → x j ∈ ℝ ∙ y → (∃ k : ℕ, (k : ℝ) = wt (x j) ∧ OrbitOrder w k) →
      (∑ a with s a = j, ρ₀ a) = ((D.poleOrder f : ℝ) / wt y) • y

end Langlands.Endoscopy.Weighted.Unramified
