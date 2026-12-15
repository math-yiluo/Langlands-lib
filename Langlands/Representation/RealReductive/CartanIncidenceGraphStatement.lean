import Langlands.Representation.RealReductive.CartanGalleryProductStatement
import Langlands.Representation.RealReductive.AdjointPolynomialGraphStatement
import Mathlib.Analysis.Calculus.ContDiff.Defs

open Module Topology Langlands.RealReductive.AdjointEnd Langlands.LinearLieGroup
open Langlands.LinearAlgebra.WeightedBasis
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- Incidence equations for the group matrix, its adjoint, a flag, an upper
representative and the bounded arguments of a fixed gallery branch. -/
def CartanIncidenceGraphStatement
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
    let w := f ∘ B.root
    let P := proj B.b (fun i => w i < 0)
    ∀ k : Eˣ, ∃ (m n l : ℕ) (p : H → ((Fin m → ℝ) × (Fin n → ℝ)) × (Fin l → ℝ) × Y)
      (q : H → Y), HasPolynomialCoordinates p ∧ HasPolynomialCoordinates q ∧
      ∀ (g : G) (N T : Eˣ) (D : W.Run T.val), D.branch = r →
        let K := k * N
        let x := (R.toUnits g).val
        let a := (R.complexAdjointUnits g).val
        let y : H := ((x, a), N.val, T.val, D.arg)
        (∀ X Z, K.val ⁅X, Z⁆ = ⁅K.val X, K.val Z⁆) →
        (∀ X Z, N.val ⁅X, Z⁆ = ⁅N.val X, N.val Z⁆) →
        (∀ z ∈ LieAlgebra.center ℂ L, N.val z = z) →
        (∀ i, N.val (B.b i) - B.b i ∈ Fgt B.b (-w) ((-w) i)) →
        IsUpper B.b (-w) N.val → IsUpper B.b w T.val → K.val * T.val = a * K.val →
        LinearMap.det (1 - (T⁻¹).val * P) ≠ 0 →
        q y = D.param ∧
        (∃ c : E → Y, c T.val = D.arg ∧ ContDiffAt ℝ 1 c T.val ∧
          ∀ᶠ U in 𝓝 T.val, ∀ (g' : G) (N' : E),
            (∀ X Z, N' ⁅X, Z⁆ = ⁅N' X, N' Z⁆) →
            (∀ z ∈ LieAlgebra.center ℂ L, N' z = z) →
            (∀ i, N' (B.b i) - B.b i ∈ Fgt B.b (-w) ((-w) i)) → IsUpper B.b w U →
            k.val * N' * U = (R.complexAdjointUnits g').val * (k.val * N') →
            p (((R.toUnits g').val, (R.complexAdjointUnits g').val), N', U, c U) = 0) ∧
        ∃ (e : L ≃ₗ[ℂ] L) (J : E →ₗ[ℂ] Y), e.toLinearMap = K.val * (1 - (T⁻¹).val * P) ∧
          (∀ v, fderiv ℝ p y v = 0 → (v.1.1 = 0 → v = 0) ∧
            ∃ X : R.lieAlgebra, let z := e.symm ((1 : ℂ) ⊗ₜ[ℝ] X)
                               v.1.1 = x * (X : A) ∧
                               v.2.1 = -(N.val * LieAlgebra.ad ℂ L (P z)) ∧
                               v.2.2.1 = T.val * LieAlgebra.ad ℂ L (z - P z) ∧
                               fderiv ℝ q y v = J v.2.2.1) ∧
          let M := Matrix.of fun i j => J (T.val * LieAlgebra.ad ℂ L (B.b (W.order j).val)) i
          M.det = ∏ i, D.diag i ∧ M.det ≠ 0 ∧
            ‖B.positiveMinor (W.chamber W.n) (D.op W.n)‖ * ‖M.det‖ ^ 2 =
              ‖B.positiveMinor f T.val‖ * (∏ i, max 1 ‖D.param i‖) ^ 2

end Langlands.RealReductive
