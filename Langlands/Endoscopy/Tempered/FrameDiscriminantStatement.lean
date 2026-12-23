import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Determinant

/-! # Discriminant and Gram determinants in centralizer coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Module LinearMap
open LinearMap (BilinForm)

universe f y u v

variable {F : Type f} [Field F] {Y : Type y} [AddCommGroup Y] [Module F Y]

/-- Determinant on the quotient by the kernel, as in the Lie discriminant
when the map is the adjoint operator. -/
def frameDiscriminant (d : Y →ₗ[F] Y) : F :=
  LinearMap.det ((ker d).mapQ (ker d) d (by
    intro z hz
    change d z ∈ ker d
    rw [mem_ker.mp hz]
    exact Submodule.zero_mem _))

/-- The pairing determinant for two families with the same index set. -/
def framePairing {J : Type u} [Fintype J] [DecidableEq J] (β : BilinForm F Y)
    (a b : J → Y) : F := (Matrix.of fun i j => β (a i) (b j)).det

/-- The determinant identity is valid at singular adjoint operators too.
The two factors that persist at a regular nilpotent point are nonzero. -/
def FrameDiscriminantStatement : Prop :=
  ∀ {F : Type f} [Field F] {Y : Type y} [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F Y] {I : Type u} [Fintype I] [DecidableEq I]
    {J : Type v} [Fintype J] [DecidableEq J] (β : BilinForm F Y) (d : Y →ₗ[F] Y)
    (c : I → Y) (p : J → Y),
    β.Nondegenerate → (∀ y z, β y (d z) = -β (d y) z) →
    Submodule.span F (Set.range c) = ker d →
    (∃ b : Basis (I ⊕ J) F Y, ⇑b = Sum.elim c p) →
    let M := Sum.elim c p
    framePairing β M M ≠ 0 ∧ framePairing β p (d ∘ p) ≠ 0 ∧
      framePairing β M M * frameDiscriminant d =
        framePairing β c c * framePairing β p (d ∘ p)

end Langlands.Endoscopy.Tempered
