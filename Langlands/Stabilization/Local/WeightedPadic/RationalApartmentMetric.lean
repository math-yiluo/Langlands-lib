import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.Endoscopy.Weighted.FormRootRealization
import Langlands.Geometry.Building.FiniteRealTorusSpace

/-! # Euclidean coordinates on a maximal split torus for twisted descent -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme GroupScheme.RealTorusSpace Endoscopy Endoscopy.SimultaneousTransfer GMFamily

universe u

/-- Relative roots before passage to a fixed apartment. The same metric
works for every rational inner correction of the twist stabilizing the torus. -/
structure RationalApartmentMetric {F : Type u} [Field F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (θ : G ≅ G) {T : CommGroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ G)
    (n : ℕ) where
  e : V T ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n)
  R : Finset (EuclideanSpace ℝ (Fin n))
  roots : IsRootSet R
  mem : ∀ r, r ∈ R ↔ ∃ χ ∈ relativeRoots i, ∀ x : V T, ⟪r, e x⟫ = eval T χ x
  invariant : ∀ (s : T ≅ T) (δ : G ≅ G), (δ = θ ∨ δ = Iso.refl G) →
    ∀ z : rationalPoints G, CommGroupScheme.groupHom s.hom ≫ i = i ≫ δ.hom ≫ (G.innerIso z).hom →
      ∀ x y, ⟪e (cocharacterRealCongr s x), e (cocharacterRealCongr s y)⟫ = ⟪e x, e y⟫

/-- A twist of finite geometric outer order admits Euclidean coordinates on
any given maximal split torus satisfying the root and invariance conditions. -/
def RationalApartmentMetricStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (θ : G ≅ G), IsConnectedReductive G →
    FiniteGeometricOuterOrder θ → ∀ {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (i : T.toGrp ⟶ G), IsMaximalSplitTorus i → ∃ n, Nonempty (RationalApartmentMetric θ i n)

#check RationalApartmentMetricStatement

end Langlands.Stabilization.Local.WeightedPadic
