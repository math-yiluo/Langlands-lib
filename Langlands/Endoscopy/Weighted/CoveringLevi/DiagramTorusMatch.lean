import Langlands.Endoscopy.Weighted.DiagramTorusMatch
import Langlands.Endoscopy.Weighted.CoveringLevi.DiagramLieFactor

/-! # A shifted torus exponential and the covering Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard CharZeroLocalField
open Principal TwistedConjugacy LocalDuality StableOrbit Langlands.GroupTheory

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} {C : DiagramAmbient P H G}
  {F K : Type} [Field F] [NormedField K] [Algebra F K]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {R : DiagramRootChart C K S}
  [IsAffineHom S.toGrp.X.hom] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [CharZero F] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [FiniteDimensional F K]

namespace DiagramTorusMatch
variable (m : DiagramTorusMatch R)

theorem cover_regular_of_levi (c : DiagramLeviRoots R) :
    ToralRegular (diagramToralPoint E K (C.h.toLinearMap.baseChange K m.barred)) := by
  apply c.regular
  rw [barred, DiagramRootCover.barred_coordinates]
  exact m.regular_points.2.2 0

variable (q : DiagramTransferRoots R) (h : DiagramFolding C)

variable {Γ S₀ Y₀ A₀ : Type*} [Group Γ] [TopologicalSpace Γ] [Group S₀]
  [MulDistribMulAction Γ S₀] [MulAction Γ Y₀] [MulAction S₀ Y₀] [SMulDistribClass Γ S₀ Y₀]
  {x₀ : MulAction.fixedPoints Γ Y₀} [CommGroup A₀] [MulDistribMulAction Γ A₀]
  (p : LieSplitting S₀ x₀ A₀) (χ : LocallyConstantH1 Γ A₀ →* ℂˣ)

/-- Lie transfer factor on the stable orbit with root arguments and
regularity obtained from the shifted exponential. -/
def leviOrbit (c : DiagramLeviRoots R) : LieOrbitFactor S₀ x₀ A₀ :=
  q.leviLieOrbit p χ c m.barred (m.fields q h) (m.cover_regular_of_levi c)

end DiagramTorusMatch
end Langlands.Endoscopy.Weighted
