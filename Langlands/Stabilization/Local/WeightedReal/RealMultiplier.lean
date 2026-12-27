import Langlands.Stabilization.Local.WeightedReal.RealGeometric
import Langlands.Stabilization.Local.WeightedReal.OrbitalPairing

/-! # Invariant smooth multipliers and the real orbital span -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff Topology
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Pointwise multiplication on compact real tests. -/
def smoothTestMul (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    {X : Type} [TopologicalSpace X] [ChartedSpace V X] {m : X → ℂ}
    (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ m) : Module.End ℂ (ManifoldTestFunction 𝓘(ℝ, V) X) where
  toFun f := ⟨m * f.val,
    (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp (hm.prodMk_space f.property.1),
    HasCompactSupport.mul_left (f := m) f.property.2⟩
  map_add' f g := Subtype.ext (mul_add m f.val g.val)
  map_smul' a f := Subtype.ext (funext fun x => mul_left_comm (m x) a (f.val x))

set_option maxHeartbeats 800000 in
/-- MW V.2.1 (8), the action on real geometric distributions and its
orbital case. The last assertion uses the actual span of orbital forms
on compact tests, including singular points. -/
def RealMultiplierStatement : Prop :=
  ∀ (h : Transfer.Archimedean.OrbitalStatement.{0})
    (G : GroupScheme (Spec (CommRingCat.of ℝ))) [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [ChartedSpace V (rationalPoints G)] [LieGroup 𝓘(ℝ, V) ∞ (rationalPoints G)]
    (α : G ≅ G) (D : SourceData α) (m : rationalPoints G → ℂ)
    (hm : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, ℂ) ∞ m),
    (∀ x y, m ((rationalTwist α).conj x y) = m y) →
    let A := realArchOrbital V D h
    let M := smoothTestMul V hm
    ∃! T : A.Q →L[ℂ] A.Q,
      (∀ f, T (A.proj f) = A.proj (M f)) ∧
      (∀ (p : Regular α) q, A.tests.eval p (T q) = m p.val * A.tests.eval p q) ∧
      (∀ S, ∀ δ ∈ A.supported S, δ.comp T ∈ A.supported S) ∧
      (∀ δ ∈ realGeom V D h, δ.comp T ∈ realGeom V D h) ∧
      ∀ (N : rationalPoints G → Subgroup (rationalPoints G))
        (hN : ∀ p, N p ≤ (rationalTwist α).centralizer p)
        (hint : ∀ (t : OrbitalDatum N) (f : ManifoldTestFunction 𝓘(ℝ, V) (rationalPoints G)),
          Integrable (weightedOrbit (rationalTwist α) t.point (hN t.point) D.ω f.val) t.orbit.ν),
        let O := orbitalForm (rationalTwist α) N hN D.ω
          (manifoldTestFunctions 𝓘(ℝ, V) (rationalPoints G)).subtype hint
        (∀ t, (O t).comp M = m t.point • O t) ∧
        ∀ δ : A.Q →L[ℂ] ℂ, (δ.comp A.proj).toLinearMap ∈ orbitalSpan O →
          δ ∈ realGeom V D h ∧ ((δ.comp T).comp A.proj).toLinearMap ∈ orbitalSpan O

end Langlands.Stabilization.Local.WeightedReal
