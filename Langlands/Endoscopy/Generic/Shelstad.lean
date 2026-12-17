import Langlands.Endoscopy.Generic.Strong
import Mathlib.RepresentationTheory.Character

/-! # Whittaker normalization by change of basepoint -/

noncomputable section
namespace Langlands.Endoscopy.Generic

universe i s g v l x

/-- The representation on the line with character the ratio to the label of `i₀`. -/
def rebaseLine {I : Type i} {S : Type s} [Group S] (η : I → S →* ℂˣ) (i₀ a : I) :
    Representation ℂ S ℂ where
  toFun t := ((η a / η i₀) t : ℂ) • (1 : Module.End ℂ ℂ)
  map_one' := by simp
  map_mul' := by
    intro s t
    ext
    simp
    rw [mul_comm (_ / _), div_mul_div_comm]

/-- Basepoint independence of the spectral ratios, generic normalization and
its consequence for the rebased representations on the component group. -/
def ShelstadStatement : Prop :=
  ∀ {I : Type i} [Fintype I] {S : Type s} [Group S] [Fintype S]
    {G : Type g} [Group G] (U : Subgroup G) (χ : U →* ℂˣ)
    {V : I → Type v} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    [∀ a, TopologicalSpace (V a)] (π : ∀ a, Representation ℂ G (V a))
    (η : I → S →* ℂˣ) {X : Type x} (q : X → S) (Δ : X → I → ℂˣ),
    let generic := fun a => ∃ ℓ : Whittaker.functionals U χ (π a),
      ℓ.val ≠ 0 ∧ Continuous ℓ.val
    Function.Injective η → Function.Surjective q →
    (∀ t a b, η a (q t) / η b (q t) = Δ t a / Δ t b) →
    (∀ t a, generic a → Δ t a = 1) →
    ∀ i₀, generic i₀ →
      (∀ t a, (rebaseLine η i₀ a).character (q t) = Δ t a) ∧
      ContinuousStrong U χ π (fun a => (rebaseLine η i₀ a).character) ∧
      ∀ {E : I → Type l} [∀ a, AddCommGroup (E a)] [∀ a, Module ℂ (E a)]
        [∀ a, FiniteDimensional ℂ (E a)] (ρ : ∀ a, Representation ℂ S (E a)),
        (∀ a, Nonempty ((ρ a).Equiv (rebaseLine η i₀ a))) →
        ContinuousStrong U χ π (fun a => (ρ a).character)

end Langlands.Endoscopy.Generic
