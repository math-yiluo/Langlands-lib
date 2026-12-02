import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent

/-!
# Smooth integral models at finite concave depths

The existence clause of Kaletha–Prasad Theorem 8.5.2 for the minimal congruent
torus filtration over the maximal unramified integers.
-/

universe u

open AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

/-- For a finite concave depth function, the associated subgroup over `F^ur`
is the group of integral points of a smooth affine model. -/
def UnramifiedConcaveModelExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom G.X.hom]
    (B : MaximalUnramified.BuildingData F G) (hT : IsTorus B.centralizer.Z)
    (x : B.Apartment) (f : characterLattice B.S → DepthIndex),
    KPApartmentData.IsDepthConcave (i := B.i) f →
    (∀ a ∈ relativeRoots B.i ∪ {0}, f a ≠ ⊤) →
    ∃ M : IntegralModel (fixedFieldIntegers F) (UnramifiedClosure F) G,
      M.IsSmooth ∧ M.integralPoints = B.depthMoyPrasad hT x f

end Langlands.Geometry.Building
