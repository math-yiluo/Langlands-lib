import Langlands.Endoscopy.Transfer.Unramified

/-! # The rows of the unit identity, with and without rational matches -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.UnitLemma
open Langlands.GroupScheme SimultaneousTransfer Spherical HarmonicAnalysis
open scoped SimultaneousTransfer.PointInstances
universe u

/-- A row whose projected point has no rational match in the twisted source:
the empty family is a transversal, and every transfer sum on the row vanishes,
whatever the coefficients and the source test. -/
def EmptyRowStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (δ : Regular φ), N.locus E δ = ∅ →
    Nonempty (N.Representatives E δ) ∧
    ∀ (R : N.Representatives E δ) (Δ : Regular φ → Regular α → ℂ)
      (f : SchwartzBruhat (rationalPoints G)), transferSum D Δ δ R f = 0

/-- `UnitMatches` split along the rows: compatible measures, vanishing of the
stable orbital integral of the target unit on every strongly ambient-regular row
without rational matches, and the transfer equation for the source unit on the
rows with matches. -/
def UnitRowsStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (B : Factors N D S) (U : SourceLevel D)
    (V : AuxiliaryLevel S) (A : Actions V),
    UnitMatches B U A ↔ N.CompatibleMeasures D S ∧ ∀ δ : N.rows E,
      (N.locus E δ.val = ∅ → ∀ T : StableRepresentatives φ δ.val,
        stableOrbitalIntegral S δ.val T A.unit = 0) ∧
      ((N.locus E δ.val).Nonempty → Nonempty (N.Representatives E δ.val) ∧
        ∀ (R : N.Representatives E δ.val) (T : StableRepresentatives φ δ.val),
          stableOrbitalIntegral S δ.val T A.unit =
            transferSum D (rawFactor B) δ.val R (U.test 1))

end Langlands.Endoscopy.Transfer.UnitLemma
