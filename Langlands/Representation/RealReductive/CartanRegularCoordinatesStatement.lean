import Langlands.Representation.RealReductive.PolynomialChartFamilyStatement
import Langlands.Representation.RealReductive.CartanGalleryProductStatement
import Langlands.Representation.RealReductive.RegularFlagLiftStatement
import Langlands.Representation.RealReductive.OrbitDirectionalSmooth

open Module Topology Langlands.RealReductive.AdjointEnd
open scoped TensorProduct
set_option autoImplicit false
namespace Langlands.RealReductive

universe u v
attribute [local instance] normedRing normedAlgebra normedAlgebraReal completeSpace
  finiteDimensionalReal
attribute [local instance high] normedSpaceReal

/-- A finite family of charts on the regular conjugates of a Cartan subgroup,
with exact cancellation of the initial positive minor in the squared Jacobian. -/
def CartanRegularCoordinatesStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) : Prop :=
  R.IsInnerType → R.zeroGroup = ⊤ →
  ∀ h : LieSubalgebra ℝ R.lieAlgebra, R.IsThetaStableCartan h →
  ∀ (B : R.CartanRootFrame h) (f : Dual ℝ (h →ₗ[ℝ] ℂ)),
    Set.InjOn f (insert 0 (Set.range B.root)) → ∀ (W : B.Gallery f)
      (d : ℕ) (a : Basis (Fin d) ℝ R.lieAlgebra),
    let L := R.complexLieAlgebra
    let E := Module.End ℂ L
    let ι := Fin (finrank ℂ L)
    let τ := Fin (finrank ℂ (R.cartanRootSpace h 0))
    let n := finrank ℂ (ℂ ⊗[ℝ] A)
    let κ := Fin n
    ∃ (r : ℕ) (Z : Fin r → PolynomialMatrixChart A d) (S : Set Eˣ)
      (φ : κ → κ → A →ₗ[ℝ] ℂ) (σ : Fin d ≃ Fin W.n ⊕ Fin W.n ⊕ τ)
      (b : E →ₗ[ℂ] L) (c : ℝ), IsCompact S ∧ 0 < c ∧
      ∀ (y : R.cartanSubgroup h) (x : G),
        let g := x * ((y : R.zeroGroup) : G) * x⁻¹
        let u := R.toUnits g
        R.IsRegular ((y : R.zeroGroup) : G) →
        ∃ (i : Fin r) (N K T : Eˣ) (D : W.Run T.val) (δ : τ → ℂ) (J : ℂ),
          N ∈ S ∧ K ∈ S ∧ K * T = R.complexAdjointUnits g * K ∧
          (∀ t, (∃ j : ι, δ t = B.b.repr (T.val (B.b j)) j ∧
              δ t * B.b.repr ((T⁻¹).val (B.b j)) j = 1) ∨
            ∃ j l : κ, δ t = φ j l u.val ∧ 1 ≤ (n : ℝ) * ‖φ l j (u⁻¹).val‖ * ‖δ t‖) ∧
          (Z i).Realizes (fun t => (R.toUnits (g * R.prodExpG a t)).val)
            (Sum.elim (fun j => -B.b.repr (b N.val) (W.opposite j).val)
              (Sum.elim D.param δ) ∘ σ) J ∧
          ‖J‖ ^ 2 * |R.weylDiscriminant g| * ‖LinearMap.det K.val‖ ^ 2 *
            ‖B.positiveMinor (W.chamber W.n) (D.op W.n)‖ =
              c ^ 2 * (∏ i, max 1 ‖D.param i‖) ^ 2 * (∏ t, ‖δ t‖) ^ 2

end Langlands.RealReductive
