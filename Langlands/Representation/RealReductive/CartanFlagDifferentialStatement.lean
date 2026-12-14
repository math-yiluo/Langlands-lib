import Langlands.Representation.RealReductive.CartanRootFrameStatement

open Module Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v

/-- Invert the linearized conjugation equations using the negative principal
minor. The endomorphism variables are the unipotent factor and the upper
representative. -/
def CartanFlagDifferentialStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsCartanSubalgebra h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)),
    let L := R.complexLieAlgebra
    let E := Module.End ℂ L
    let w := f ∘ B.root
    let P := proj B.b (fun i => w i < 0)
    ∀ (k N T : Eˣ) (a : E),
      let K := k * N
      (∀ x y, K.val ⁅x, y⁆ = ⁅K.val x, K.val y⁆) →
      (∀ x y, N.val ⁅x, y⁆ = ⁅N.val x, N.val y⁆) →
      (∀ x y, T.val ⁅x, y⁆ = ⁅T.val x, T.val y⁆) →
      IsUpper B.b (-w) N.val → IsUpper B.b w T.val → K.val * T.val = a * K.val →
      LinearMap.det (1 - (T⁻¹).val * P) ≠ 0 →
      ∃ e : L ≃ₗ[ℂ] L, e.toLinearMap = K.val * (1 - (T⁻¹).val * P) ∧
        ∀ (V : L) (D U : E),
          (∀ x y, D ⁅x, y⁆ = ⁅D x, N.val y⁆ + ⁅N.val x, D y⁆) →
          (∀ z ∈ LieAlgebra.center ℂ L, D z = 0) →
          (∀ i, D (B.b i) ∈ Fgt B.b (-w) ((-w) i)) → IsUpper B.b w U →
          k.val * D * T.val + K.val * U = a * LieAlgebra.ad ℂ L V * K.val + a * (k.val * D) →
          let z := e.symm V
          D = -(N.val * LieAlgebra.ad ℂ L (P z)) ∧ U = T.val * LieAlgebra.ad ℂ L (z - P z)

end Langlands.RealReductive
