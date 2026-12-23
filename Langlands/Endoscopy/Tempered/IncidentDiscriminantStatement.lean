import Langlands.Endoscopy.Tempered.FrameDiscriminantStatement
import Langlands.Endoscopy.Weighted.JordanDeterminant
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Discriminant comparison along an incident orbit -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Module Weighted
open LinearMap (BilinForm)

universe f y u v

/-- The locus reached by scalar dilation and an isometry with the prescribed
transformation laws for the adjoint operator and centralizer vectors. -/
def frameDilationLocus {F : Type f} [Field F] {Y : Type y} [AddCommGroup Y] [Module F Y]
    {I : Type u} (β : BilinForm F Y) (d : Y → Y →ₗ[F] Y) (c : Y → I → Y)
    (k : I → ℕ) (X : Y) : Set Y :=
  {w | ∃ (a : Fˣ) (g : Y ≃ₗ[F] Y), (∀ y z, β (g y) (g z) = β y z) ∧
    (∀ z, d w (g z) = (a : F) • g (d X z)) ∧
    ∀ i, c w i = (a : F) ^ k i • g (c X i)}

/-- The centralizer Gram determinant at an incident point is the quotient
 determinant times a nonvanishing ratio calculated at the limiting point. -/
def IncidentDiscriminantStatement : Prop :=
  ∀ {F : Type f} [NontriviallyNormedField F] [CompleteSpace F]
    {Y : Type y} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
    {I : Type u} [Fintype I] [DecidableEq I] {J : Type v} [Fintype J] [DecidableEq J]
    (β : BilinForm F Y) (d : Y → Y →ₗ[F] Y) (c : Y → I → Y) (k : I → ℕ)
    (p : J → Y) (X x : Y),
    β.Nondegenerate → (∀ w y z, β y (d w z) = -β (d w y) z) →
    (∀ z, Continuous (fun w => d w z)) → (∀ i, Continuous (fun w => c w i)) →
    (∀ᶠ w in 𝓝 x, Submodule.span F (Set.range (c w)) = LinearMap.ker (d w)) →
    (∃ b : Basis (I ⊕ J) F Y, ⇑b = Sum.elim (c x) p) →
    finrank F (Y ⧸ LinearMap.ker (d X)) = ∑ i, 2 * k i →
    x ∈ closure (frameDilationLocus β d c k X) →
    let M := Sum.elim (c x) p
    framePairing β M M ≠ 0 ∧ framePairing β p (d x ∘ p) ≠ 0 ∧
      framePairing β (c X) (c X) =
        detModuloKernel (d X) * (framePairing β M M / framePairing β p (d x ∘ p))

end Langlands.Endoscopy.Tempered
