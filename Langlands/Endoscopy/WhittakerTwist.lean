import Langlands.Endoscopy.GLTwist
import Langlands.Representation.Whittaker.Algebraic
import Langlands.TraceFormula.TwistedOrbital

/-! # Whittaker normalization and twisted coefficients -/

noncomputable section
namespace Langlands.Endoscopy
open Whittaker TraceFormula

universe u v w t
variable {G : Type u} [Group G] {k : Type v} [Field k]
  {V : Type w} [AddCommGroup V] [Module k V]
  {N : Subgroup G} {χ : N →* kˣ}

/-- The normalization equations of AGIKMS §1.4 on the module carrying the functional. -/
structure WhittakerTwist (θ : G ≃* G) (ρ : Representation k G V)
    (ℓ : functionals N χ ρ) where
  op : V ≃ₗ[k] V
  nonzero : ℓ ≠ 0
  intertwine : ∀ g v, op (ρ g v) = ρ (θ g) (op v)
  normalized : ∀ v, ℓ.val (op v) = ℓ.val v

namespace WhittakerTwist
variable {θ : G ≃* G} {ρ : Representation k G V} {ℓ : functionals N χ ρ}
  (T : WhittakerTwist θ ρ ℓ)

theorem coefficient (v : V) (g : G) :
    (coefficientMap ρ ℓ (T.op v)).val (θ g) = (coefficientMap ρ ℓ v).val g := by
  change ℓ.val (ρ (θ g) (T.op v)) = ℓ.val (ρ g v)
  rw [← T.intertwine, T.normalized]

theorem unique_op (S : WhittakerTwist θ ρ ℓ) (hinj : Function.Injective (coefficientMap ρ ℓ)) :
    T.op = S.op := by
  ext v
  apply hinj
  ext g
  obtain ⟨x, rfl⟩ := θ.surjective g
  exact (T.coefficient v x).trans (S.coefficient v x).symm

theorem involutive (hθ : Function.Involutive θ) (hinj : Function.Injective (coefficientMap ρ ℓ)) :
    Function.Involutive T.op := by
  intro v
  apply hinj
  ext g
  have h := (T.coefficient (T.op v) (θ g)).trans (T.coefficient v g)
  rwa [hθ] at h

/-- Evaluation at a twisted conjugate, in the left quotient convention. -/
theorem twisted_coefficient (x δ : G) (v : V) :
    (coefficientMap ρ ℓ (T.op v)).val (twistedConj θ x δ) =
      (coefficientMap ρ ℓ (T.op (ρ x v))).val (x⁻¹ * δ) := by
  change ℓ.val (ρ (x⁻¹ * δ * θ x) (T.op v)) = ℓ.val (ρ (x⁻¹ * δ) (T.op (ρ x v)))
  rw [map_mul, Module.End.mul_apply, T.intertwine]

variable {F : Type u} [Field F] {E : Type t} [Field E] [Algebra F E]
  {σ : E ≃ₐ[F] E} {n : ℕ} {hσ : σ * σ = 1}
  {U : Subgroup (GeneralLinear n E)} {ψ : U →* kˣ}
  {π : Representation k (GeneralLinear n E) V} {Ω : functionals U ψ π}

/-- Successive changes of representative combine in the order `x * y`. -/
theorem gl_coefficient (W : WhittakerTwist (glTwist σ n hσ) π Ω)
    (x y δ : GeneralLinear n E) (v : V) :
    (coefficientMap π Ω (W.op v)).val
      (twistedConj (glTwist σ n hσ) y (twistedConj (glTwist σ n hσ) x δ)) =
    (coefficientMap π Ω (W.op (π (x * y) v))).val ((x * y)⁻¹ * δ) := by
  rw [twistedConj_mul, W.twisted_coefficient]

end WhittakerTwist
end Langlands.Endoscopy
