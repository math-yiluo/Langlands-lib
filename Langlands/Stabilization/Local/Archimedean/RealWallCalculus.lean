import Langlands.Stabilization.Local.Archimedean.RealOrdinaryJump

/-! # Differentiation and summation of real wall contributions -/

noncomputable section
set_option autoImplicit false
open Filter Set
open scoped Topology ContDiff
namespace Langlands.Stabilization.Local.Archimedean

/-- A finite expansion on a punctured open chart, with a term smooth across
its centre. The two families enter with opposite signs. -/
structure WallExpansion {n : ℕ} (W : RealWall n) {Y S : Type} [Fintype Y] [Fintype S]
    (F : EuclideanSpace ℝ (Fin n) → ℂ) (A : Y → EuclideanSpace ℝ (Fin n) → ℂ)
    (B : S → EuclideanSpace ℝ (Fin n) → ℂ) where
  regular : Set (EuclideanSpace ℝ (Fin n))
  isOpen : IsOpen regular
  ray : ∀ᶠ r in 𝓝[≠] (0 : ℝ), W.line r ∈ regular
  phi : EuclideanSpace ℝ (Fin n) → ℂ
  smooth : ∃ v, IsOpen v ∧ W.point ∈ v ∧ ContDiffOn ℝ ∞ phi v
  smoothOn : ContDiffOn ℝ ∞ phi regular
  left : ∀ y, ContDiffOn ℝ ∞ (A y) regular
  right : ∀ s, ContDiffOn ℝ ∞ (B s) regular
  eqn : ∀ x ∈ regular, F x = phi x + (∑ y, A y x) - ∑ s, B s x

/-- Normalize the compact term to coefficient one after transporting a symbol.
The last assertion allows the compact expansion to hold up to a term with
zero one-sided limits. -/
def RealWallCalculusStatement : Prop :=
  (∀ (f g f' : ℝ → ℂ) (k m : ℂ) (e o e' o' : Prop), JumpPair f g k e o →
    (e' → e) → (o' → o) → (∀ᶠ r in 𝓝[≠] (0 : ℝ), f' r = m * f r) →
    JumpPair f' (fun r => m * (k * g r)) 1 e' o') ∧
  (∀ {I : Type} [Fintype I] (f : ℝ → ℂ) (g : I → ℝ → ℂ) (k : ℂ) (e o : Prop),
    (∀ i, JumpPair f (g i) ((Fintype.card I : ℂ) * k) e o) → Nonempty I →
    JumpPair f (fun r => k * ∑ i, g i r) 1 e o) ∧
  ∀ {n : ℕ} (W : RealWall n) {Y S : Type} [Fintype Y] [Fintype S]
    (F : EuclideanSpace ℝ (Fin n) → ℂ) (A : Y → EuclideanSpace ℝ (Fin n) → ℂ)
    (B : S → EuclideanSpace ℝ (Fin n) → ℂ), WallExpansion W F A B →
    ∀ (U : MvPolynomial (Fin n) ℂ) (a : Y → ℝ → ℂ) (b : S → ℝ → ℂ) (g : ℝ → ℂ) (k : ℂ),
    (∀ y, JumpPair (W.splitRay U (A y)) (a y) 1 (W.reflection U = U) (W.reflection U = -U)) →
    (∀ s, JumpPair (W.splitRay U (B s)) (b s) 1 (W.reflection U = U) (W.reflection U = -U)) →
    (∃ c d, WallLimits g c d) → (W.reflection U = -U →
      WallLimits (fun r => (∑ y, a y r) - (∑ s, b s r) - k * g r) 0 0) →
    JumpPair (W.splitRay U F) g k (W.reflection U = U) (W.reflection U = -U)

end Langlands.Stabilization.Local.Archimedean
