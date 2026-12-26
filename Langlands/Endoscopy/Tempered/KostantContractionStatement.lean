import Langlands.Ngo.KostantSquare

/-! # Rational contraction of a Kostant slice and the incident orbit -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Filter
open GroupScheme.GmCoordinateAction
open scoped _root_.CategoryTheory.MonObj _root_.Topology

universe u v w i j

set_option maxHeartbeats 1200000 in
/-- A rational model with the principal cocharacter contracts the Kostant
slice to its lowering vector. This locates the representative in any
exhaustive row with a unique incident index. -/
def KostantContractionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [Field K] [Algebra F K] (G : GroupScheme (Spec (CommRingCat.of K)))
    [IsAffineHom G.X.hom] (p : SplitPinning G), GoodCharacteristic K p.base →
    letI : Module F (Additive (lieKernel G K)) := Module.compHom _ (algebraMap F K)
    ∀ {M : Type v} [Group M] {V : Type w} [AddCommGroup V] [Module F V]
      [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul F V] [MulAction M V]
      (J : V →ₗ[F] Additive (lieKernel G K)) (α : Fˣ → M) (s : Fˣ),
      Function.Injective J →
      (∀ (t : Fˣ) y, J (α t • y) = adjoint G K
        (unitPoint (C := CommAlgCat.of (CommRingCat.of K) K) (Units.map (algebraMap F K) t) ≫
          (principalGm p).hom.hom) (J y)) →
      Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0) →
      ∀ x y, J x = principalMinus p → InKostantSlice p (J y) →
      Tendsto (fun n : ℕ => (s ^ 2) ^ n • (α (s ^ n) • y)) atTop (𝓝 x) ∧
      ∀ {I : Type i} {Z : Type j} (X : I → V) (χ : V → Z) (b : Z) (i₀ : I),
        χ y = b → (∀ z, χ z = b → ∃ i, ∃ g : M, g⁻¹ • X i = z) →
        (∀ i, x ∈ closure (Set.range (fun q : ℕ × M => (s ^ 2) ^ q.1 • (q.2⁻¹ • X i))) ↔ i = i₀) →
        ∃ g : M, g • X i₀ = y

end Langlands.Endoscopy.Tempered
