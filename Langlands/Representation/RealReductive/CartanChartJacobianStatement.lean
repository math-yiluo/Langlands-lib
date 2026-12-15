import Langlands.Representation.RealReductive.CartanRootGalleryStatement
import Mathlib.LinearAlgebra.TensorProduct.Lift

open Module Langlands.LinearAlgebra.WeightedBasis
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Fixed linear coordinate rows and their Jacobian on the group variations
specified by the flag and gallery equations. -/
def CartanChartJacobianStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)),
    Set.InjOn f (insert 0 (Set.range B.root)) → ∀ W : B.Gallery f,
    let L := R.complexLieAlgebra
    let E := Module.End ℂ L
    let Y := Fin W.n → ℂ
    let w := f ∘ B.root
    let P := proj B.b (fun i => w i < 0)
    let ι := Fin (finrank ℂ L)
    let τ := Fin (finrank ℂ (R.cartanRootSpace h 0))
    let I := Fin W.n ⊕ Fin W.n ⊕ τ
    ∀ (κ : Type) (μ : κ → Dual ℂ L),
      (∀ z ∈ LieAlgebra.center ℂ L, (∀ j, μ j z = 0) → z = 0) →
    ∀ (m : ℕ) (a : Basis (Fin m) ℝ R.lieAlgebra),
      ∃ (σ : Fin m ≃ I) (s : τ → ι ⊕ κ) (b : E →ₗ[ℂ] L) (c : ℂ), c ≠ 0 ∧
        ∀ φ : κ → A →ₗ[ℝ] ℂ,
          ∃ Q : A × E × E × Y →ₗ[ℝ] (Fin m → ℂ),
            (∀ (x : A) (N T : E) (y : Y),
              let δ := Sum.elim (fun i => B.b.repr (T (B.b i)) i) (fun j => φ j x)
              Q (x, N, T, y) = (Sum.elim (fun i => -B.b.repr (b N) (W.opposite i).val)
                (Sum.elim y (δ ∘ s))) ∘ σ) ∧
            ∀ (x : A) (N T K H : E) (e : L ≃ₗ[ℂ] L) (J : E →ₗ[ℂ] Y),
              (∀ j, ∀ Z ∈ LieAlgebra.center ℂ L,
                ((φ j).comp ((LinearMap.mulLeft ℝ x).comp R.lieAlgebra.toSubmodule.subtype)).liftBaseChange
                  ℂ Z = φ j x * μ j Z) →
              (∀ i, N (B.b i) - B.b i ∈ Fgt B.b (-w) ((-w) i)) → IsUpper B.b w T →
              (∀ Z ∈ LieAlgebra.center ℂ L, K Z = Z) → e.toLinearMap = K * (1 - H * P) →
              let z := fun j => e.symm ((1 : ℂ) ⊗ₜ[ℝ] a j)
              let D := fun j => -(N * LieAlgebra.ad ℂ L (P (z j)))
              let U := fun j => T * LieAlgebra.ad ℂ L (z j - P (z j))
              let M := Matrix.of fun i j => J (T * LieAlgebra.ad ℂ L (B.b (W.order j).val)) i
              let δ := Sum.elim (fun i => B.b.repr (T (B.b i)) i) (fun j => φ j x)
              (Matrix.of fun i j => Q (x * (a j : A), D j, U j, J (U j)) i).det *
                LinearMap.det e.toLinearMap = c * M.det * ∏ t, δ (s t)

end Langlands.RealReductive
