import Langlands.Stabilization.Local.WeightedCharacters.MaximalWeight
import Langlands.Stabilization.Local.Weighted.DescentCoefficients

/-! # The two projections in unramified endoscopic descent -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Langlands.Stabilization.Local.Weighted

universe u

/-- Map from the connected fixed centre to the pair of translate spaces. -/
def descentProjection {T : Type} [CommGroup T] (B C : Subgroup T) :
    T →* (T ⧸ B) × (T ⧸ C) :=
  (QuotientGroup.mk' B).prod (QuotientGroup.mk' C)

/-- The weighted sum of stable terms in the coordinates of the fixed-centre
corollary. `A` is the ambient centre in `T`. The groups `D t` are the full
fixed endoscopic centres inside the fixed centre of the endoscopic Levi. -/
def sumTranslates {Z : Type} [CommGroup Z] {T : Subgroup Z} (A : Subgroup T)
    (U : Finset (T ⧸ A)) (D : (T ⧸ A) → Subgroup Z) (f : (T ⧸ A) → ℂ) : ℂ :=
  ∑ t ∈ U, (A.relIndex ((D t).subgroupOf T) : ℂ)⁻¹ * f t

/-- The coefficient comparison used in Mœglin–Waldspurger X.4.1, pp. 1181–1182,
for a complementary pair of intermediate Levi spaces. The product of the two
endoscopic sums times `d` is the sum of the products times the stable `e`. -/
def DescentFibreStatement : Prop :=
  ∀ {Z : Type} [CommGroup Z] (T : Subgroup Z) (A B C : Subgroup T), B ⊔ C = ⊤ →
    let p := descentProjection B C
    ∀ (h : A ≤ p.ker), A.relIndex (B ⊓ C) ≠ 0 →
    let q := weightClass p h
    Function.Surjective p ∧ p.ker = B ⊓ C ∧ (∀ t : T, q (QuotientGroup.mk t) = p t) ∧
    ∀ (X : Finset (T ⧸ B)) (Y : Finset (T ⧸ C)),
    ∃ U : Finset (T ⧸ A), (∀ t, t ∈ U ↔ (q t).1 ∈ X ∧ (q t).2 ∈ Y) ∧
      U.card = X.card * Y.card * A.relIndex (B ⊓ C) ∧
      ∀ (D : (T ⧸ A) → Subgroup Z) (F : (T ⧸ B) → Subgroup Z) (H : (T ⧸ C) → Subgroup Z),
      (∀ x ∈ X, B ≤ (F x).subgroupOf T) → (∀ y ∈ Y, C ≤ (H y).subgroupOf T) →
      (∀ t ∈ U, A ≤ (D t).subgroupOf T ∧ D t ≤ F (q t).1 ⊓ H (q t).2 ∧ D t ⊔ T = ⊤) →
      (∀ t ∈ U, A.relIndex ((D t).subgroupOf T) * (D t).relIndex (F (q t).1 ⊓ H (q t).2) =
        A.relIndex (B ⊓ C) * (B.relIndex ((F (q t).1).subgroupOf T) *
          C.relIndex ((H (q t).2).subgroupOf T))) ∧
      ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
        (aG aM aL aR : Submodule ℝ E), DescentComplementary aG aM aL aR →
      ∀ (f : (T ⧸ B) → ℂ) (g : (T ⧸ C) → ℂ),
        sumTranslates A U D (fun t =>
          (descentE aG aM aL aR (D t) (F (q t).1) (H (q t).2) : ℂ) * f (q t).1 * g (q t).2) =
        (descentD aG aM aL aR : ℂ) * sumTranslates B X F f * sumTranslates C Y H g

end Langlands.Stabilization.Local.WeightedCharacters
