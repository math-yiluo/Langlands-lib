import Langlands.Stabilization.Descent.DescentSpecialization
import Langlands.Stabilization.Descent.DescentInvariant
import Langlands.Stabilization.Descent.DescentAuxiliary
import Langlands.Stabilization.Descent.DescentAverage

/-! # The first evaluation of the transfer sum on the auxiliary quotient -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global Endoscopy.SimultaneousTransfer DescentSpecialization Filter
open scoped Classical RestrictedProduct

universe v w

namespace DescentEvaluation

variable {F : Type} [Field F] [NumberField F] {G : Place F → Type} [∀ v, Group (G v)]
  {A C B : Tests.{v,w}} {J : Type}

/-- Local and global comparison inputs for one change of representative.
The common perturbation uses the new germs of the change of normalization. -/
def Comparison (V : Finset (Place F)) (K : ∀ v, Subgroup (G v))
    (ω : (Πʳ v, [G v, K v]) →* ℂˣ) (u h : Πʳ v, [G v, K v])
    (M : Matching A B) (N : Matching C B) (f : A.Test) (f₀ : C.Test) (δ δ' : J → ℂˣ) : Prop :=
  Outside K V u ∧ Outside K V h ∧
  ∃ (R : DescentRows M N) (c i g : ℂˣ), R.Laws f f₀ c i g ∧
    ∀ j, ∃ (L : DescentInvariant.LocalProducts V (δ j) (δ' j) g (c * i⁻¹))
      (P : Arguments V L.new),
      P.Comparison (fun v => ω (RestrictedProduct.mulSingle K v (u v * h v)))

end DescentEvaluation

/-- MW VII.7.2, with the auxiliary summands from VII.7.1(3). The comparison
hypotheses are used only when there are parameters. -/
def DescentEvaluationStatement : Prop :=
  DescentGermStatement.{0} → DescentRowsStatement.{v,w} → DescentLimitStatement.{0,0} →
  DescentInvariantStatement.{0,v,w} → DescentSpecializationStatement →
  ∀ {F : Type} [Field F] [NumberField F] (V : Finset (Place F))
    {G : Place F → Type} [∀ v, Group (G v)] (K : ∀ v, Subgroup (G v))
    (ω : (Πʳ v, [G v, K v]) →* ℂˣ) {I : Type} [Group I] [TopologicalSpace I]
    (ωI ωH : I →* ℂˣ) (M H : Subgroup I)
    {C B : Tests.{v,w}} (N : Matching C B) (T₀ : C.Q →ₗ[ℂ] B.Q) (f₀ : C.Test),
    N.IsTransfer T₀ → N.Determines →
    ∀ (P₀ J D : Type) [Fintype P₀] [Fintype J] [Fintype D] (δ : J → ℂˣ)
      (Y : D → DescentTerm B) (h : Finset (Place F) → D → Πʳ v, [G v, K v])
      (U : Finset (Place F) → D → Type) [∀ W d, Group (U W d)] [∀ W d, Fintype (U W d)]
      (L : ∀ W d, DescentAuxiliary (Y d) ωI ωH M H (U W d))
      (s : ∀ W d, U W d → Πʳ v, [G v, K v])
      (δ' : ∀ W d, U W d → J → ℂˣ),
    let Δ := ∑ j, (δ j : ℂ)
    let y₀ := T₀ (C.classOf f₀)
    let a := fun W d => (L W d).summand
    (Nonempty J → Nonempty (P₀ ≃ J)) →
    (IsEmpty D → Δ = 0) → (IsEmpty J → ∀ᶠ W in atTop, descentAverage (a W) = 0) →
    (Nonempty J → ∀ᶠ W in atTop, ∀ d u,
      ωI ((L W d).rep u) = ω (s W d u) ∧ (Y d).weight = ω (h W d) ∧
      DescentEvaluation.Comparison V K ω (s W d u) (h W d)
        ((L W d).aux u) N (Y d).f f₀ δ (δ' W d u)) →
    ∀ᶠ W in atTop,
      (∀ d u, Δ • y₀ = (∑ j, (δ' W d u j : ℂ)) • (L W d).T u ((Y d).A.classOf (Y d).f) ∧
        (∀ j, δ' W d u j = ω (s W d u * h W d)) ∧ Δ • y₀ = (Nat.card J : ℂ) • a W d u) ∧
      Δ • y₀ = ((Nat.card P₀ : ℂ) / Nat.card D) • descentAverage (a W)

end Langlands.Stabilization.Descent
