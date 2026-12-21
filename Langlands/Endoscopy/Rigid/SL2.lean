import Langlands.Endoscopy.Rigid.InnerTwist
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! # Rigid inner twists of `SL₂` (Kaletha 2016, §3 and §5.1, for `G = SL₂`, `Z = μ₂`)

The cohomology `H¹(u → W, μ₂ → SL₂)` on `K`-points, and the inner form attached to a rigid
cocycle, described by the twisted Galois action on `M₂(K)`. -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.SL2

open Matrix

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- The Galois action on `SL₂(K)`, entrywise. -/
instance galoisAction : MulDistribMulAction (K ≃ₐ[F] K) (SpecialLinearGroup (Fin 2) K) where
  smul σ g := SpecialLinearGroup.map (σ : K →+* K) g
  one_smul g := by ext i j; rfl
  mul_smul σ τ g := by ext i j; rfl
  smul_mul σ g h := map_mul _ g h
  smul_one σ := map_one _

theorem smul_apply (σ : K ≃ₐ[F] K) (g : SpecialLinearGroup (Fin 2) K) (i j : Fin 2) :
    (σ • g) i j = σ (g i j) := rfl

/-- `μ₂(K) = {±1}`, the centre of `SL₂(K)` (Mathlib's `SpecialLinearGroup.mem_center_iff`). -/
abbrev center : Subgroup (SpecialLinearGroup (Fin 2) K) := Subgroup.center _

variable [IsGalois F K]

/-- The inner form of `M₂` attached to a cocycle `z : W → SL₂(K)`: the matrices fixed by the
twisted action `X ↦ z(w) · w(X) · z(w)⁻¹` of `W` (Kaletha §5.1; `w` acts entrywise through
`W → Γ`). For a rigid cocycle this action factors through `Γ`, its fixed points form a central
simple `F`-algebra of dimension `4`, and the corresponding inner form of `SL₂` is its group of
elements of reduced norm `1`. -/
def twistedFixed (W : UExtension F K) (z : TwistedConjugacy.Cocycle W.carrier
    (SpecialLinearGroup (Fin 2) K)) : Set (Matrix (Fin 2) (Fin 2) K) :=
  {X | ∀ w : W.carrier,
    (z.val w : Matrix (Fin 2) (Fin 2) K) * X.map (W.proj w) * ((z.val w)⁻¹ :
      SpecialLinearGroup (Fin 2) K) = X}

end Langlands.Endoscopy.Rigid.SL2
