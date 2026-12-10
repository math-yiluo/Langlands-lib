import Langlands.Representation.Clifford.Types
import Langlands.Representation.Archimedean.HarishChandraPair
import Mathlib.Algebra.Lie.UniversalEnveloping

/-!
# Transport of `(𝔤, K)`-modules along linear isomorphisms

For a linear isomorphism `e : V ≃ₗ[ℂ] W`, a representation `ρ` of `K` and a Lie algebra
action `π` of `L` on `V` are carried to `W` by conjugation, `k ↦ e ρ(k) e⁻¹` and
`X ↦ e π(X) e⁻¹`. The `(𝔤, K)`-module condition of a Harish-Chandra pair is preserved. See
the paired Markdown.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe uK uL uV uW

variable {K : Type uK} [Group K] {L : Type uL} [LieRing L] [LieAlgebra ℂ L]
  {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]

theorem transportRep_apply (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ K V) (k : K) (w : W) :
    Langlands.Clifford.transportRep e ρ k w = e (ρ k (e.symm w)) :=
  rfl

/-- The Lie algebra action `X ↦ e π(X) e⁻¹` of `L` on `W`. -/
def transportLie (e : V ≃ₗ[ℂ] W) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) : L →ₗ⁅ℂ⁆ Module.End ℂ W :=
  e.lieConj.toLieHom.comp π

theorem transportLie_apply (e : V ≃ₗ[ℂ] W) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (X : L) (w : W) :
    transportLie e π X w = e (π X (e.symm w)) :=
  rfl

/-- `e` intertwines `ρ` with the transported representation. -/
def transportIntertwining (e : V ≃ₗ[ℂ] W) (ρ : Representation ℂ K V) :
    ρ.IntertwiningMap (Langlands.Clifford.transportRep e ρ) :=
  { toLinearMap := e.toLinearMap
    isIntertwining' := fun k => by
      ext v
      simp [transportRep_apply] }

/-- The `(𝔤, K)`-module condition is preserved by transport along a linear isomorphism. -/
theorem isGKModule_transport (P : HarishChandraPair K L) [TopologicalSpace K]
    {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V} (h : P.IsGKModule ρ π)
    (e : V ≃ₗ[ℂ] W) : P.IsGKModule (Langlands.Clifford.transportRep e ρ) (transportLie e π) := by
  refine ⟨fun w => ?_, fun w ℓ => ?_, fun γ X hγ w ℓ => ?_, fun k X w => ?_⟩
  · have hw := (h.1 (e.symm w)).map (transportIntertwining e ρ)
    have he : transportIntertwining e ρ (e.symm w) = w := e.apply_symm_apply w
    rwa [he] at hw
  · exact h.2.1 (e.symm w) (ℓ ∘ₗ e.toLinearMap)
  · exact h.2.2.1 γ X hγ (e.symm w) (ℓ ∘ₗ e.toLinearMap)
  · simp only [transportRep_apply, transportLie_apply, LinearEquiv.symm_apply_apply, h.2.2.2]

/-- The extension of the transported action to the enveloping algebra is the conjugate of
the extension of `π`. -/
theorem lift_transportLie (e : V ≃ₗ[ℂ] W) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) :
    UniversalEnvelopingAlgebra.lift ℂ (transportLie e π) =
      (e.conjAlgEquiv ℂ).toAlgHom.comp (UniversalEnvelopingAlgebra.lift ℂ π) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  ext X w
  simp [transportLie_apply,
    LinearEquiv.conjAlgEquiv_apply]

theorem lift_transportLie_apply (e : V ≃ₗ[ℂ] W) (π : L →ₗ⁅ℂ⁆ Module.End ℂ V)
    (u : UniversalEnvelopingAlgebra ℂ L) (w : W) :
    UniversalEnvelopingAlgebra.lift ℂ (transportLie e π) u w =
      e (UniversalEnvelopingAlgebra.lift ℂ π u (e.symm w)) := by
  rw [lift_transportLie]
  rfl

end Langlands.Archimedean.HarishChandraPair
