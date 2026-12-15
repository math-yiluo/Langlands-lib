import Langlands.Representation.RealReductive.CartanGalleryProductStatement
import Langlands.Representation.RealReductive.PolynomialCoordinatesStatement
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

/-- A local triangular family lifts to the incidence equations with exactly
its tangent space and specified variations of the flag, triangle and parameters. -/
def CartanIncidenceLiftStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  letI := moduleNormedRing A
  letI := moduleNormedAlgebra A
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)) (W : B.Gallery f)
    (r : Fin W.n → Bool),
    let L := R.complexLieAlgebra
    let E := Module.End ℂ L
    let Y := Fin W.n → ℂ
    let H := (A × E) × E × E × Y
    let C := centralizerGroup L (LieAlgebra.center ℂ L : Set L) ∅
    let w := f ∘ B.root
    let P := proj B.b (fun i => w i < 0)
    ∀ k : Eˣ, ∃ (m n l : ℕ) (p : H → ((Fin m → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) × Y)
      (q : H → Y), HasPolynomialCoordinates p ∧ HasPolynomialCoordinates q ∧
      ∀ (d : ℕ) (a : Basis (Fin d) ℝ R.lieAlgebra) (g : G) (N T : (Fin d → ℝ) → Eˣ)
        (D : W.Run (T 0).val), D.branch = r →
        let γ := fun t => g * R.prodExpG a t
        let K := fun t => k * N t
        let x := (R.toUnits g).val
        let y : H := ((x, (R.complexAdjointUnits g).val), (N 0).val, (T 0).val, D.arg)
        ContDiffAt ℝ 1 (fun t => (N t).val) 0 → ContDiffAt ℝ 1 (fun t => (T t).val) 0 →
        (∀ᶠ t in 𝓝 0, K t ∈ C ∧ N t ∈ C ∧
          (∀ i, (N t).val (B.b i) - B.b i ∈ Fgt B.b (-w) ((-w) i)) ∧
          IsUpper B.b (-w) (N t).val ∧ IsUpper B.b w (T t).val ∧
          K t * T t = R.complexAdjointUnits (γ t) * K t) →
        LinearMap.det (1 - ((T 0)⁻¹).val * P) ≠ 0 →
        q y = D.param ∧ ∃ u : (Fin d → ℝ) → H, u 0 = y ∧ ContDiffAt ℝ 1 u 0 ∧
          (∀ᶠ t in 𝓝 0, (u t).1.1 = (R.toUnits (γ t)).val ∧ p (u t) = 0) ∧
          (∀ v, fderiv ℝ p y v = 0 → ∃ w, fderiv ℝ u 0 w = v) ∧
          ∃ (e : L ≃ₗ[ℂ] L) (J : E →ₗ[ℂ] Y),
            e.toLinearMap = (K 0).val * (1 - ((T 0)⁻¹).val * P) ∧
            (∀ j,
                  let v := fderiv ℝ u 0 (Pi.single j 1)
                  let z := e.symm ((1 : ℂ) ⊗ₜ[ℝ] a j)
                  v.1.1 = x * (a j : A) ∧ v.2.1 = -((N 0).val * LieAlgebra.ad ℂ L (P z)) ∧
                  v.2.2.1 = (T 0).val * LieAlgebra.ad ℂ L (z - P z) ∧
                  fderiv ℝ q y v = J v.2.2.1) ∧
            (Matrix.of fun i j => J ((T 0).val * LieAlgebra.ad ℂ L (B.b (W.order j).val)) i).det =
              ∏ i, D.diag i

end Langlands.RealReductive
