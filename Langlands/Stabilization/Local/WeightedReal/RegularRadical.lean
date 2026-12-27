import Langlands.Stabilization.Local.WeightedReal.OrbitalIntegral

/-! # Scalar normalization through regular real perturbations -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology Classical
open Langlands.GroupScheme Langlands.Endoscopy Langlands.GMFamily SimultaneousTransfer
open scoped CategoryTheory.MonObj SimultaneousTransfer.PointInstances Transfer.Archimedean
  NNReal RealInnerProductSpace

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Assume the indicated nonzero restricted root spaces of the central exponential
span the Lie algebra of the radical. Then the radical change of variables holds
eventually on regular heights and its discriminant-normalized scalar has the
indicated finite limit. -/
def RegularRadicalStatement
    {G M : GroupScheme (Spec (CommRingCat.of ℝ))} {θ : G ≅ G} {τ : M ≅ M}
    {D : LeviChart θ τ} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (X : RealJData D R a) (p : rationalPoints M)
    (P : RealParabolic D) [IsAffineHom P.U.X.hom] [IsAffine P.U.X.left]
    [LocallyOfFiniteType P.U.X.hom]
    (du : Measure (rationalPoints P.U)) [du.IsHaarMeasure] : Prop :=
  let T := (restrictedRoots a R).erase 0
  let i := rationalPoints.map (P.radical ≫ P.incl)
  let j := rationalPoints.map D.j
  let I := Lie.targetMapLinear (P.radical ≫ P.incl) ℝ
  let F := fun H => Lie.targetMapLinear (G.innerIso (j (X.exp H))).hom ℝ
  let W := fun β : T => ⨅ H, LinearMap.ker ((F H) ∘ₗ I - Real.exp ⟪β.val, H⟫ • I)
  let y := fun H => X.exp H * p
  let b := (Lie.targetMapLinear P.action.hom ℝ).det
  (⨆ β, W β) = ⊤ →
  ∃ α : a → (P.U ≅ P.U),
    (∀ H, (α H).hom ≫ P.radical ≫ P.incl =
      (P.radical ≫ P.incl) ≫ (adjointAt θ (D.point (y H))).hom) ∧
    b ≠ 0 ∧
    let A := fun H => Lie.targetMapLinear (α H).hom ℝ
    let d := fun H => (LinearMap.id - Lie.targetMapLinear (α H).inv ℝ).det
    let c := fun H => Real.toNNReal |(d H)⁻¹| * Real.toNNReal |b⁻¹|
    (∀ᶠ H in regularApproach R a, d H ≠ 0 ∧ ∀ x : rationalPoints M,
      let v := X.exp H * (rationalTwist τ).conj x p
      du.map (fun n => (rationalTwist θ).conj (i n) (D.point v)) =
        c H • du.map (fun n => j v * i n * D.z)) ∧
    Tendsto (fun H => realDiscriminantRoot θ (D.point (y H)) * (c H : ℝ))
      (regularApproach R a) (𝓝 (realDiscriminantRoot τ p * Real.sqrt |(A 0).det| * |b⁻¹|))

#check RegularRadicalStatement

end Langlands.Stabilization.Local.WeightedReal
