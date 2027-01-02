import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral
import Langlands.Stabilization.Local.WeightedReal.RealRegularFamily
import Langlands.Stabilization.Local.WeightedReal.RootComparison

/-! # Root denominators for the twisted radical substitution -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean
  RealInnerProductSpace ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Uniformly near zero on the regular locus, the conjugator solving the radical
substitution takes its regular functions in the algebra containing the orbit
and radical coordinates, smooth height functions and inverse root forms. -/
def RealRadicalPolynomialStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (p : rationalPoints M)
    (P : RealParabolic D) [IsAffineHom P.U.X.hom] [IsAffine P.U.X.left]
    [LocallyOfFiniteType P.U.X.hom] : Prop :=
  let T := (restrictedRoots a R).erase 0
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let I := Lie.targetMapLinear (P.radical ≫ P.incl) ℝ
  let F := fun H => Lie.targetMapLinear (G.innerIso (j (X.exp H))).hom ℝ
  let W := fun β : T => ⨅ H, LinearMap.ker ((F H) ∘ₗ I - Real.exp ⟪β.val, H⟫ • I)
  (⨆ β, W β) = ⊤ →
  ∃ N ∈ 𝓝 (0 : a), ∀ {Y : Type} (S : Subalgebra ℝ (Y → ℝ)) (h : Y → a)
      (v : Y → rationalPoints M) (u : Y → rationalPoints P.U),
    (∀ y, h y ∈ N ∩ regularHeights T) →
    (∀ f : a → ℝ, ContDiff ℝ ∞ f → (fun y => f (h y)) ∈ S) →
    (∀ β ∈ T, (fun y => ⟪β, h y⟫⁻¹) ∈ S) →
    (∀ y, ∃ x, v y = (rationalTwist τ).conj x p) →
    RegularIn S v → RegularIn S u →
    ∃ g : Y → rationalPoints P.U, RegularIn S g ∧
      ∀ y n, let m := X.exp (h y) * v y
             (rationalTwist θ).conj (i n) (D.point m) = j m * i (u y) * D.z ↔ n = g y

#check RealRadicalPolynomialStatement

end Langlands.Stabilization.Local.WeightedReal
