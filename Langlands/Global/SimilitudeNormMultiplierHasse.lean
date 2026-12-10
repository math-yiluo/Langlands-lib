import Langlands.Algebra.CentralSimple.NumberFieldLandherr
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormProof

/-! # Local-global lifting of the reduced norm and multiplier -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

universe u

namespace Langlands.CentralSimple.UnitaryPoints

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root

variable {F E B : Type u} [Field F] [NumberField F] [Field E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  [FiniteDimensional E B] [Algebra.IsCentral E B] [IsSimpleRing B]

local notation "K" v:max => Global.placeCompletion F v

/-- Local lifts of a prescribed multiplier and reduced norm at all completions of the
fixed field of a unitary involution. -/
def HasLocalNormMultiplierLifts (τ : FirstKindInvolution F B) (c : Fˣ) (z : Eˣ) : Prop :=
  ∀ v : Global.Place F, ∃ x : (K v ⊗[F] B)ˣ,
    (x : K v ⊗[F] B) * τ.baseChange (K v) x = (1 : K v) ⊗ₜ[F] algebraMap F B (c : F) ∧
      (relativeNorm F E B (K v) x : E ⊗[F] K v) = (z : E) ⊗ₜ[F] (1 : K v)

/-- Landherr's theorem and the unitary norm theorem lift a locally realized
norm and multiplier to a single rational similitude. -/
theorem exists_normMultiplier_of_local (τ : FirstKindInvolution F B)
    (hτ : ∀ a : E, τ (algebraMap E B a) = algebraMap E B (conjugation F E a))
    (c : Fˣ) (z : Eˣ) (hlocal : HasLocalNormMultiplierLifts τ c z) :
    ∃ x : Bˣ, (x : B) * τ x = algebraMap F B (c : F) ∧
      reducedNorm E B E ((1 : E) ⊗ₜ[E] (x : B)) = z := by
  let y := Units.map (algebraMap F B).toMonoidHom c
  have hy : τ (y : B) = y := τ.map_algebraMap (c : F)
  obtain ⟨g, hg⟩ := numberFieldLandherr F E B τ hτ y hy
    (fun v => by
      obtain ⟨x, hx, _⟩ := hlocal v
      exact ⟨x, hx.symm⟩)
  let norm := (reducedNormUnits E B E).comp
    (Units.map (Algebra.TensorProduct.includeRight : B →ₐ[E] E ⊗[E] B).toMonoidHom)
  let z' := (norm g)⁻¹ * z
  have hlift (v : Global.Place F) :
      ∃ x : (K v ⊗[F] B)ˣ, x ∈ unitaryPoints τ (K v) ∧
        (relativeNorm F E B (K v) x : E ⊗[F] K v) = (z' : E) ⊗ₜ[F] (1 : K v) := by
    obtain ⟨x, hx, hxnorm⟩ := hlocal v
    let g₀ := Units.map
      (Algebra.TensorProduct.includeRight : B →ₐ[F] K v ⊗[F] B).toMonoidHom g
    let j := Units.map
      (Algebra.TensorProduct.includeLeft : E →ₐ[E] E ⊗[F] K v).toMonoidHom
    have hg₀ : (g₀ : K v ⊗[F] B) * τ.baseChange (K v) g₀ =
        (1 : K v) ⊗ₜ[F] algebraMap F B (c : F) := by
      change ((1 : K v) ⊗ₜ[F] (g : B)) * τ.baseChange (K v) ((1 : K v) ⊗ₜ[F] (g : B)) =
        (1 : K v) ⊗ₜ[F] (y : B)
      rw [FirstKindInvolution.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        one_mul, ← hg]
    refine ⟨g₀⁻¹ * x, ?_, ?_⟩
    · have hleft : (↑g₀⁻¹ : K v ⊗[F] B) * ((1 : K v) ⊗ₜ[F] algebraMap F B (c : F)) =
          τ.baseChange (K v) g₀ := by
        rw [← hg₀, ← mul_assoc, Units.inv_mul, one_mul]
      rw [mem_unitaryPoints, Units.val_mul, FirstKindInvolution.map_mul, mul_assoc,
        ← mul_assoc (x : K v ⊗[F] B), hx, ← mul_assoc, hleft, ← FirstKindInvolution.map_mul,
        Units.inv_mul, FirstKindInvolution.map_one]
    · have hgnorm : relativeNorm F E B (K v) g₀ = j (norm g) :=
        Units.ext (relativeNorm_includeRight F E B (K v) g)
      have hxn : relativeNorm F E B (K v) x = j z := Units.ext hxnorm
      have he : relativeNorm F E B (K v) (g₀⁻¹ * x) = j z' := by
        rw [map_mul, map_inv, hgnorm, hxn, ← map_inv, ← map_mul]
      exact congrArg Units.val he
  obtain ⟨x, hx, hxnorm⟩ := numberFieldUnitaryNorm F E B τ hτ z' hlift
  refine ⟨g * x, ?_, ?_⟩
  · rw [Units.val_mul, FirstKindInvolution.map_mul, mul_assoc, ← mul_assoc (x : B),
      hx, one_mul, ← hg]
    rfl
  · have hxn : norm x = z' := Units.ext hxnorm
    change (norm (g * x) : E) = (z : E)
    rw [map_mul, hxn]
    change ((norm g * ((norm g)⁻¹ * z) : Eˣ) : E) = (z : E)
    rw [← mul_assoc, mul_inv_cancel, one_mul]

end Langlands.CentralSimple.UnitaryPoints
