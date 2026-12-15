import Mathlib.Analysis.Complex.Circle
import Mathlib.RepresentationTheory.Coinduced
import Langlands.Group.LeftQuotient

/-! # Rational pullback in the chart `aθ` of a twisted space

Pointwise formula of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.5.1, pp. 1203–1204. The functions here are actual functions
on the group, before imposing analytic conditions.
-/

noncomputable section

namespace Langlands.Endoscopy.RationalPullback

open Langlands.QuotientIntegration

universe u

variable {G : Type u} [Group G] (Γ : Subgroup G)

/-- All left `Γ`-invariant complex functions on `G`. -/
abbrev Functions := Representation.coindV Γ.subtype (Representation.trivial ℂ Γ ℂ)

/-- Positive right translation, `R(x)φ(g) = φ(gx)`. -/
abbrev rightAction : Representation ℂ G (Functions Γ) :=
  Representation.coind Γ.subtype (Representation.trivial ℂ Γ ℂ)

/-- The actual function on left cosets associated to an invariant function. -/
def onQuotient (φ : Functions Γ) : LeftQuotient Γ → ℂ :=
  descend Γ φ.val (fun h g => φ.property h g)

/-- The unique `t` with `g(aθ) = (dθ)t`, for a rational `dθ`. -/
def argument (θ : G ≃* G) (d : Γ) (a g : G) : G :=
  θ.symm (d.val⁻¹ * g * a)

/-- The pointwise operator for `γ = aθ`, computed using `δ = dθ`. -/
def action (θ : G ≃* G) (hθ : ∀ x : G, θ x ∈ Γ ↔ x ∈ Γ)
    (ω : G →* Circle) (hω : ∀ x ∈ Γ, ω x = 1) (d : Γ) (a : G) :
    Functions Γ →ₗ[ℂ] Functions Γ where
  toFun φ := ⟨fun g => (ω (argument Γ θ d a g) : ℂ) * φ.val (argument Γ θ d a g), by
    intro h g
    let k : Γ := ⟨θ.symm (d.val⁻¹ * h.val * d.val), by
      apply (hθ _).mp
      rw [θ.apply_symm_apply]
      exact Γ.mul_mem (Γ.mul_mem (Γ.inv_mem d.property) h.property) d.property⟩
    have e : argument Γ θ d a (h.val * g) = k.val * argument Γ θ d a g := by
      simp only [argument, k, ← map_mul]
      simp [mul_assoc]
    change (ω (argument Γ θ d a (h.val * g)) : ℂ) * φ.val (argument Γ θ d a (h.val * g)) =
      (ω (argument Γ θ d a g) : ℂ) * φ.val (argument Γ θ d a g)
    have hk (t : G) : φ.val (k.val * t) = φ.val t := φ.property k t
    rw [e, map_mul, hω _ k.property, one_mul, hk]⟩
  map_add' φ ψ := by
    apply Subtype.ext
    funext g
    exact mul_add _ _ _
  map_smul' c φ := by
    apply Subtype.ext
    funext g
    exact mul_left_comm _ c _

/-- Transformation under the given subgroup by its unitary character.
Centrality is imposed separately in the transport statement. -/
def TransformsBy (A : Subgroup G) (χ : A →* Circle) (φ : Functions Γ) : Prop :=
  ∀ (z : A) (g : G), φ.val (z.val * g) = (χ z : ℂ) * φ.val g

end Langlands.Endoscopy.RationalPullback
