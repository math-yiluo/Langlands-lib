import Langlands.Global.TorusIdealSum

/-! # Euler expansion of an ideal profile -/

noncomputable section

open NumberField
open scoped nonZeroDivisors Classical

namespace Langlands.Global.IdealCount

universe u v

/-- The additive mass of a box cut out by integral ideals, with each integral
ring of mass one. -/
def boxMass {ι : Type v} [Fintype ι] {K : ι → Type u} [∀ i, Field (K i)]
    [∀ i, NumberField (K i)] (J : ∀ i, Ideal (𝓞 (K i))) : ℝ :=
  ∏ i, (Ideal.absNorm (J i) : ℝ)⁻¹

/-- The part of a product of integral ideals lying on the rational torus. -/
def inBox {ι : Type v} {K : ι → Type u} [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    (J : ∀ i, Ideal (𝓞 (K i))) (t : ∀ i, (K i)ˣ) : Prop :=
  ∀ i, (t i).val ∈ (J i : FractionalIdeal (𝓞 (K i))⁰ (K i))

/-- Local signed corrections supported on integral ideal boxes over disjoint
sets of primes have a global ideal expansion with the same total mass. -/
def EulerIdealProfileStatement : Prop :=
  ∀ {ι : Type v} [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, NumberField (K i)]
    {V : Type u} (A : V → Type u) (J : ∀ v, A v → ∀ i, Ideal (𝓞 (K i))) (d : ∀ v, A v → ℝ),
    (∀ v a i, J v a i ≠ ⊥) →
    (∀ v w, v ≠ w → ∀ a b i, IsCoprime (J v a i) (J w b i)) →
    (∀ v, Summable (fun a => d v a * boxMass (J v a))) →
    Summable (fun v => ∑' a, ‖d v a * boxMass (J v a)‖) →
    ∃ (α : Type u) (I : α → ∀ i, (FractionalIdeal (𝓞 (K i))⁰ (K i))ˣ) (c : α → ℝ),
      HasSum (fun a => c a * ∏ i, mass (I a i))
        (∏' v, (1 + ∑' a, d v a * boxMass (J v a))) ∧
      ∀ t : ∀ i, (K i)ˣ, idealProfile I c t =
        if inBox (fun i => (⊤ : Ideal (𝓞 (K i)))) t then
          ∏' v, (1 + ∑' a, if inBox (J v a) t then d v a else 0)
        else 0

end Langlands.Global.IdealCount
