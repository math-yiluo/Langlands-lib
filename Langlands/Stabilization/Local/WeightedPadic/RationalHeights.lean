import Langlands.Stabilization.Local.WeightedPadic.HeightCoordinates
import Langlands.Stabilization.Local.WeightedPadic.HeightSupport
import Langlands.Stabilization.Local.Weighted.HeightLatticeStatement
import Langlands.Stabilization.Local.Weighted.LeviHeightStatement
import Langlands.Stabilization.Local.Weighted.SourceExtension
import Langlands.Stabilization.Local.SourceHeight

/-! # Lattice coordinates and spectral parameters for a rational twisted Levi -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe v w

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
  (L : SourceLevi X M)
  (e : Weighted.HeightImage M.α ≃+ Λ) (g : Weighted.HeightImage X.α ≃+ Γ)

/-- The map back to the original ambient height group, including the Levi origin. -/
def projectHeight (x : Λ) : Weighted.HeightImage X.α :=
  Weighted.leviHeight L.L (e.symm x)

/-- Linear projection in lattice coordinates on both sides. -/
def projectLinear : Λ →+ Γ :=
  g.toAddMonoidHom.comp ((Weighted.leviHeightLinear L.L).comp e.symm.toAddMonoidHom)

/-- Ambient chart with height zero at the image of the chosen Levi origin. -/
def basedAmbient : HeightChart (rationalPoints X.G) Γ :=
  heightCoordinates (Weighted.twistedHeight X.α) g
    (-g ((Weighted.twistedHeight X.α).height L.L.z))

/-- The original normalized regular orbital integrals with their heights in `Λ`. -/
def latticeOrbits (M : SourceSpace F) (e : Weighted.HeightImage M.α ≃+ Λ) :=
  orbitalCoordinates e (Weighted.sourceChart M) 0

/-- Realized homogeneous and affine heights in fixed-character coordinates. -/
def HasLatticeCoordinates (M : SourceSpace F) : Prop :=
  (∃! h : heightLattice M.α ≃+ Weighted.HeightImage M.α,
    ∀ m : rationalPoints M.G,
      h ((rationalHeightChart M.α 0).height m) = (Weighted.twistedHeight M.α).height m) ∧
  (∀ (δ m : rationalPoints M.G),
    affineHeight M.α (rationalTwist M.α) δ m =
      (rationalHeightChart M.α 0).height m - (rationalHeightChart M.α 0).height δ) ∧
  let n := Module.finrank ℤ (Weighted.HeightImage M.α)
  FullLattice (Weighted.heightLattice n) ∧
    Nonempty (Weighted.HeightImage M.α ≃+ Weighted.heightLattice n)

/-- Lattice realization, projection and Fourier conventions for the rational Levi
and ambient group, including the translation in the multiplier formula. -/
def RationalHeightsStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M),
    HasLatticeCoordinates M ∧ HasLatticeCoordinates X ∧
    ∀ {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
      {B : Type w} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
      (e : Weighted.HeightImage M.α ≃+ Λ) (g : Weighted.HeightImage X.α ≃+ Γ),
      FullLattice Λ → FullLattice Γ →
      let C := Weighted.twistedHeight X.α
      let D := Weighted.twistedHeight M.α
      let p := projectLinear L e g
      (∀ x, g (projectHeight L e x) = p x + g (C.height L.L.z)) ∧
      (∀ m, projectHeight L e (e (D.height m)) = C.height (L.L.chart.j m) ∧
        p (e (D.height m)) = (basedAmbient L g).height (L.L.chart.j m)) ∧
      (∀ j, (latticeOrbits M e).ht j = e (D.height j.val)) ∧
      (∀ b : Weighted.HeightImage X.α → ℂ,
        let b' := fun y => b (g.symm (y + g (C.height L.L.z)))
        (basedAmbient L g).compactCut b' = C.compactCut b ∧
        ∀ x, b' (p x) = b (projectHeight L e x)) ∧
      (∃! pull : RealTorus Γ →+ RealTorus Λ, DualProjection p pull) ∧
      ∃! prob : Measure (RealTorus Λ), prob.IsAddHaarMeasure ∧ IsProbabilityMeasure prob

end Langlands.Stabilization.Local.WeightedPadic
