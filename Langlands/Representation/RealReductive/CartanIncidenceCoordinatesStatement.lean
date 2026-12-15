import Langlands.Representation.RealReductive.PolynomialChartFamilyStatement
import Langlands.Representation.RealReductive.CartanGalleryProductStatement
import Langlands.Representation.RealReductive.RegularFlagLiftStatement
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

open Module Topology Langlands.RealReductive.AdjointEnd Langlands.LinearLieGroup
open Langlands.LinearAlgebra.WeightedBasis Langlands.RealReductive.AdjointCentralizer
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- Polynomial coordinate choices on the incidence equations with an exact
Jacobian identity and a finite selection of matrix entries for the center. -/
def CartanIncidenceCoordinatesStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)),
    Set.InjOn f (insert 0 (Set.range B.root)) → ∀ (W : B.Gallery f)
      (d : ℕ) (a : Basis (Fin d) ℝ R.lieAlgebra),
    let L := R.complexLieAlgebra
    let E := Module.End ℂ L
    let C := centralizerGroup L (LieAlgebra.center ℂ L : Set L) ∅
    let w := f ∘ B.root
    let P := proj B.b (fun i => w i < 0)
    let ι := Fin (finrank ℂ L)
    let τ := Fin (finrank ℂ (R.cartanRootSpace h 0))
    let n := finrank ℂ (ℂ ⊗[ℝ] A)
    let κ := Fin n
    ∃ (φ : κ → κ → A →ₗ[ℝ] ℂ) (σ : Fin d ≃ Fin W.n ⊕ Fin W.n ⊕ τ) (s : τ → ι ⊕ κ)
      (b : E →ₗ[ℂ] L) (c : ℂ), c ≠ 0 ∧
      (∀ (u : Aˣ) (j : κ), ∃ i, 1 ≤ (n : ℝ) * ‖φ j i (u⁻¹).val‖ * ‖φ i j u.val‖) ∧
      ∀ (ρ : κ → κ) (r : Fin W.n → Bool) (k : Eˣ), ∃ Z : PolynomialMatrixChart A d,
        ∀ (g : G) (N T : (Fin d → ℝ) → Eˣ) (D : W.Run (T 0).val), D.branch = r →
        let γ := fun t => g * R.prodExpG a t
        let K := fun t => k * N t
        let x := (R.toUnits g).val
        let Δ := LinearMap.det (1 - ((T 0)⁻¹).val * P)
        ContDiffAt ℝ 1 (fun t => (N t).val) 0 → ContDiffAt ℝ 1 (fun t => (T t).val) 0 →
        (∀ᶠ t in 𝓝 0, K t ∈ C ∧ N t ∈ C ∧
          (∀ i, (N t).val (B.b i) - B.b i ∈ Fgt B.b (-w) ((-w) i)) ∧
          IsUpper B.b (-w) (N t).val ∧ IsUpper B.b w (T t).val ∧
          K t * T t = R.complexAdjointUnits (γ t) * K t) → Δ ≠ 0 →
        let δ := Sum.elim (fun i => B.b.repr ((T 0).val (B.b i)) i) (fun j => φ (ρ j) j x)
        let z := Sum.elim (fun i => -B.b.repr (b (N 0).val) (W.opposite i).val)
          (Sum.elim D.param (δ ∘ s)) ∘ σ
        ∃ J : ℂ, Z.Realizes (fun t => (R.toUnits (γ t)).val) z J ∧
          J * (LinearMap.det (K 0).val * Δ) = c * (∏ i, D.diag i) * ∏ t, δ (s t)

end Langlands.RealReductive
