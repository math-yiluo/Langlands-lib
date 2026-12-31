import Langlands.Stabilization.Local.WeightedPadic.RationalApartmentMetric
import Langlands.Stabilization.Local.WeightedPadic.ApartmentAlignment

/-! # The fixed apartment in a rational split torus -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace GMFamily

universe u

/-- A Euclidean model of the fixed cocharacter space, with its induced metric
and the vectors representing restrictions of characters. -/
structure RationalFixedApartment {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {θ : G ≅ G} {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
    {n : ℕ} (D : RationalApartmentMetric θ i n) (σ : T ≅ T) (k : ℕ) where
  f : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] V T
  inj : Function.Injective f
  fixed : ∀ x, cocharacterRealCongr σ x = x ↔ ∃ y, f y = x
  metric : ∀ x y, ⟪D.e (f x), D.e (f y)⟫ = ⟪x, y⟫
  root : characterLattice T → EuclideanSpace ℝ (Fin k)
  pair : ∀ χ y, ⟪root χ, y⟫ = eval T χ (f y)
  R : Finset (EuclideanSpace ℝ (Fin k))
  roots : IsRootSet R
  mem : ∀ r, r ∈ R ↔ ∃ χ ∈ relativeRoots i, root χ = r

/-- Every based action yields such a model for the given ambient metric. -/
def RationalFixedApartmentStatement : Prop :=
  ∀ {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {θ : G ≅ G} {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} {n : ℕ} (D : RationalApartmentMetric θ i n) (A : BasedApartmentAction θ i),
    ∃ k, Nonempty (RationalFixedApartment D A.σ k)

#check RationalFixedApartmentStatement

end Langlands.Stabilization.Local.WeightedPadic
