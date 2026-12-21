import Langlands.Stabilization.Local.WeightedCharacters.AdjointLFactor
import Langlands.Global.Factors.FiniteComparisonStatement

/-! # Central shifts of the unramified parameters -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter Langlands.Stabilization.Coefficient
open Langlands.Global.FunctionalEquationComparison

universe u v

/-- The unramified normalizing ratio at `z = dα(λ)`. -/
def weightRatio (L : ℂ → ℂ) (z : ℂ) : ℂ := L z / L (z + 1)

/-- Twist the Frobenius value by a central element over the identity of the Weil group. -/
def shiftedFrobenius {W : Type u} [Group W] {R : TwistedMatrixLGroup W}
    (t : twistFixed R) (x : ComplexGL R.n × W) : ComplexGL R.n × W :=
  (t.val * x.1, x.2)

/-- Mœglin–Waldspurger X.4.1, pp. 1177–1178. The shift `d` in the argument
of the partial L-function corresponds to twisting by central Frobenius values
`t`. The normalizing ratio factors as a meromorphic function under transfer. -/
def SpectralShiftStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] (R : TwistedMatrixLGroup W)
    (G : Subgroup (ComplexGL R.n)) (α : twistFixed R →* ℂˣ)
    {ι : Type v} (N : ι → ℕ), (∀ i, 1 < N i) →
    ∀ (x : ι → ComplexGL R.n × W), (∀ i, x i ∈ R.group) →
    let V := adjointWeight G (twistFixed R) α
    let g := fun i => (x i).1
    ∀ (h : ∀ i, ∀ X ∈ V, matrixAd (g i) X ∈ V) (L : ℂ → ℂ),
    HasPartialL N (adjointEuler V g h) L →
    NonzeroMeromorphic L ∧ NonzeroMeromorphic (weightRatio L) ∧
    (∀ (t : ι → twistFixed R) (d : ℂ), (∀ i, (t i).val ∈ neutral (twistFixed R)) →
      (∀ i, (α (t i) : ℂ) = (N i : ℂ) ^ (-d)) →
      let y := fun i => shiftedFrobenius (t i) (x i)
      let a := fun i => (y i).1
      (∀ i, y i ∈ R.group) ∧
      (∀ {b : W → ComplexGL R.n} (E : EndoscopicDatum R b), ∀ i, x i ∈ E.group → y i ∈ E.group) ∧
      ∃ k : ∀ i, ∀ X ∈ V, matrixAd (a i) X ∈ V,
        (∀ i (s : ℂ), (adjointEuler V a k i).eval ((N i : ℂ) ^ (-s)) =
          (adjointEuler V g h i).eval ((N i : ℂ) ^ (-(d + s)))) ∧
        HasPartialL N (adjointEuler V a k) (fun s => L (d + s)) ∧
        ∀ F, HasPartialL N (adjointEuler V a k) F → MeromorphicEq F (fun s => L (d + s))) ∧
    (∀ {b : W → ComplexGL R.n} (E : EndoscopicDatum R b),
      R.dual ≤ G → R.twist ∈ Subgroup.normalizer (G : Set _) → Function.Surjective α →
      (∀ i, x i ∈ E.group) → (∀ i, g i ∈ Subgroup.normalizer (G : Set _)) →
      (∀ i, E.cocycle (x i).2 ∈ Subgroup.centralizer (G : Set _)) →
      let P := adjointPiece G (twistFixed R) α E.s
      ∃ (k : ∀ q i, ∀ X ∈ P q, matrixAd (g i) X ∈ P q) (S : Finset (twistFixed R ⧸ α.ker)),
        (∀ q, q ∈ S ↔ P q ≠ ⊥) ∧
        ∀ (M : (twistFixed R ⧸ α.ker) → ℂ → ℂ),
          (∀ q ∈ S, HasPartialL N (adjointEuler (P q) g (k q)) (M q)) →
          MeromorphicEq (weightRatio L) (∏ q ∈ S, weightRatio (M q)))

end Langlands.Stabilization.Local.WeightedCharacters
