import Langlands.TraceFormula.Local.EquisingularJ

/-! # A common relative discriminant for all nearby Jordan decompositions -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.Local.Weighted

open GroupScheme Endoscopy.SimultaneousTransfer TraceFormula.Local
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w

/-- The semisimple parts need not be chosen continuously. The fixed
factor at the original point works for every nearby Jordan decomposition. -/
def RelativeDiscriminantLaws : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G M : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType M.X.hom] [IsAffineHom G.X.hom] [IsAffineHom M.X.hom]
    (α : G ≅ G) (β : M ≅ M) (L : LeviCoordinates α β) (p : rationalPoints M)
    (C : PointCentralizer α (L.chart.j p)),
    (∃ j : identityComponent C.Z ⟶ M, j ≫ L.levi ≫ L.incl = identityComponentι C.Z ≫ C.i) →
    ∀ᶠ y in 𝓝 p, L.modulus y = L.modulus p ∧ L.jac y = L.jac p ∧
      ∀ {I : Type v} [Finite I] {V : Type w} [NormedAddCommGroup V]
        [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : ParabolicHeights α β I V)
        (J : D.Jordan y), D.parabolic D.base = L →
        L.modulus J.s = L.modulus p ∧ L.jac J.s = L.jac p ∧
        sqrtDiscriminant α (D.point J.s) =
          (Real.sqrt (L.modulus p : ℝ) : ℂ) * (L.jac p : ℂ) * sqrtDiscriminant β J.s

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.RelativeDiscriminantLaws
