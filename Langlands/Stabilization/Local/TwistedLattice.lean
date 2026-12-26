import Langlands.Stabilization.Local.ProjectedLattice
import Langlands.Stabilization.Local.TwistedRows
import Langlands.Endoscopy.Weighted.LeviTorusPairing
import Langlands.GroupScheme.Reductive.RationalPointDensityStatement

/-! # The twisted orbital height in the projected Levi lattice -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Endoscopy.Weighted
open Langlands.Stabilization.Local.Weighted
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe v

/-- The height group of the normalized source in coordinates on the
real span of the cocharacters of the split Levi torus. -/
def TwistedLatticeStatement : Prop :=
  ProjectedLatticeStatement.{0,v} → ReductiveRationalPointDensityStatement.{0} →
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {A₀ : CommGroupScheme (Spec (CommRingCat.of F))} {i : A₀.toGrp ⟶ G}
    {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {Rr : RootRealization i R}
    {m : M.G ⟶ G} {δ : G ⟶ G} (V : LeviTorus Rr m δ (rationalPoints.mapEquiv M.α)),
    let H := projectedHeight M.G V.project
    DiscreteTopology ↥H.range ∧ Spectral.FullLattice H.range ∧
    ∃ e : HeightImage M.α ≃+ H.range, ∀ x : rationalPoints M.G,
      e ((twistedHeight M.α).height x) = H.rangeRestrict (Additive.ofMul x)

end Langlands.Stabilization.Local.Twisted
