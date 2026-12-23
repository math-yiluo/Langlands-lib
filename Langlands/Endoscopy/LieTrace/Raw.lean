import Langlands.Endoscopy.LieTrace.Transfer

/-! Restoring the fourth term of the ordinary Lie algebra transfer factor. -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieKernel
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] {ψ : UnitaryAdditiveCharacter F}

/-- The factor acting on unnormalized orbital integrals, including the fourth term. -/
def rawFactor (D : OrdinaryData G H) (y : Space H) (x : Space G) : ℂ :=
  D.Δ y x * ((lieDiscriminantFactor F x : ℂ) / lieDiscriminantFactor F y)

/-- Orbital integral with the quotient measure of the kernel. -/
def rawOrbital (P : Kernel G ψ) (x : Space G) (hx : Regular G x)
    (f : SchwartzBruhat (Space G)) : ℂ :=
  ActionOrbital.orbitalIntegral (rationalPoints G) x (P.measures x hx).ν f.val

/-- Removal of the discriminant normalization on one row, allowing an empty source. -/
def RawMatchingStatement : Prop :=
  ∀ {F K : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [Field K] [Algebra F K] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [LocallyOfFiniteType G.X.hom]
    [LocallyOfFiniteType H.X.hom] {ψ : UnitaryAdditiveCharacter F}
    {D : OrdinaryData G H} {P : Kernel G ψ} {Q : Kernel H ψ}
    {f : SchwartzBruhat (Space G)} {h : SchwartzBruhat (Space H)},
    OrdinaryMatches K D P Q f h → ∀ y ∈ D.rows,
      (lieDiscriminantFactor F y : ℂ) ≠ 0 →
      ∀ (X : Orbits G {x | D.image y x}) (Y : Orbits H (stable H K y))
        (hx : ∀ i, Regular G (X.point i)) (hy : ∀ j, Regular H (Y.point j)),
        (∀ j, lieDiscriminantFactor F (Y.point j) = lieDiscriminantFactor F y) →
        (∑ i, rawFactor D y (X.point i) * rawOrbital P (X.point i) (hx i) f) =
          ∑ j, rawOrbital Q (Y.point j) (hy j) h

end Langlands.Endoscopy.LieTrace
