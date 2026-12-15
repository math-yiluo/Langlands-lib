import Langlands.Representation.RealReductive.RegularFlagLiftStatement
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Langlands.Representation.RealReductive.CartanTriangularityStatement

open Langlands.LinearLieGroup Module Topology Filter
open Langlands.RealReductive.AdjointEnd Langlands.RealReductive.AdjointCentralizer
open Langlands.LinearAlgebra.WeightedBasis
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- Local triangularization over product coordinates with a finite choice of flag
charts and compact control of the conjugating units at the origin. -/
def RegularTriangularLiftStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ →
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)),
    Set.InjOn f (insert 0 (Set.range B.root)) →
    let L := R.complexLieAlgebra
    let E := Module.End ℂ L
    let H := centralizerGroup L (LieAlgebra.center ℂ L : Set L) ∅
    let w := f ∘ B.root
    ∃ (s : Finset Eˣ) (S : Set Eˣ), IsCompact S ∧
      ∀ (m : ℕ) (a : Basis (Fin m) ℝ R.lieAlgebra) (g : R.cartanSubgroup h),
      let y := ((g : R.zeroGroup) : G)
      R.IsRegular y → ∀ x : G,
        let γ := fun t => x * y * x⁻¹ * R.prodExpG a t
        ∃ k ∈ s, ∃ N T : (Fin m → ℝ) → Eˣ,
          N 0 ∈ S ∧ k * N 0 ∈ S ∧
          ContDiffAt ℝ 1 (fun t => (N t).val) 0 ∧ ContDiffAt ℝ 1 (fun t => (T t).val) 0 ∧
          gr B.b w (T 0).val = (R.complexAdjoint y : E) ∧
          ∀ᶠ t in 𝓝 0,
            let K := k * N t
            K ∈ H ∧ N t ∈ H ∧
            (∀ i, (N t).val (B.b i) - B.b i ∈ Fgt B.b (-w) ((-w) i)) ∧
            IsUpper B.b (-w) (N t).val ∧ IsUpper B.b w (T t).val ∧
            B.FixesModuloPositive f (T t).val ∧ K * T t = R.complexAdjointUnits (γ t) * K

end Langlands.RealReductive
