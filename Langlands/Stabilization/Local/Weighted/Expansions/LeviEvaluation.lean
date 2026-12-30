import Langlands.Stabilization.Local.Weighted.Expansions.InductionFibre

/-! # Evaluation for a finite-index induction on the larger Levi -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Induction

universe u v w

/-- Inflate the induced Levi representation along `r` and include the
normalization of induction along `P`. -/
def leviInducingAction {H M : Type u} [Group H] [Group M]
    [TopologicalSpace H] [TopologicalSpace M] [IsTopologicalGroup M]
    {P : Subgroup H} {B : Subgroup M} {V : Type v} [AddCommGroup V] [Module ℂ V]
    (r : P →* M) (χ : SmoothCharacter ℂ P) (ρ : Representation ℂ B V) :=
  twist χ.toMonoidHom ((smoothInduced B ρ).comp r)

/-- Formula (4) of III.2.4 with evaluation at the identity on the
finite-index induced representation. -/
def LeviEvaluationStatement : Prop :=
  ∀ {G H M : Type u} [Group G] [Group H] [Group M]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace M]
    [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup M]
    [SigmaCompactSpace G] [LocallyCompactSpace H] [T2Space H] [SigmaCompactSpace H]
    (i : G →* H), Continuous i →
    ∀ (P : Subgroup H) [CompactSpace (LeftQuotient P)], IsClosed (P : Set H) →
    (∀ x : H, ∃ (a : P) (g : G), x = a.val * i g) →
    ∀ (r : P →* M), Continuous r →
    ∀ (χ : SmoothCharacter ℂ P) (B : Subgroup M), IsOpen (B : Set M) →
    ∀ {V : Type (max u v)} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ B V),
    IsSmooth ρ →
    ∀ {J : Type w} [Finite J] (Q : J → Subgroup G) (σ : ∀ j, Representation ℂ (Q j) V)
      (t : J → H) (p : J → P) (s : J → G),
    (∀ j, t j = (p j).val * i (s j)) →
    (∀ j g, g ∈ Q j ↔ t j * i g * (t j)⁻¹ ∈ P) →
    Function.Bijective (fun j => quotientMap B (r (p j))) →
    (∀ j (q : Q j) (a : P), t j * i q.val = a.val * t j →
      ∃ ha : r a ∈ B, ∀ z, σ j q z = (χ.toMonoidHom a : ℂ) • ρ ⟨r a, ha⟩ z) →
    Function.Bijective (fun f : SmoothFunctions B ρ => fun j => eval B ρ f (r (p j))) ∧
    ∃! R : SmoothFunctions P (leviInducingAction r χ ρ) ≃ₗ[ℂ] (∀ j, SmoothFunctions (Q j) (σ j)),
      (∀ F j g, eval (Q j) (σ j) (R F j) g =
        eval B ρ (eval P (leviInducingAction r χ ρ) F (t j * i g)) 1) ∧
      ∀ g F j, R (smoothInduced P (leviInducingAction r χ ρ) (i g) F) j =
        smoothInduced (Q j) (σ j) g (R F j)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.LeviEvaluationStatement
