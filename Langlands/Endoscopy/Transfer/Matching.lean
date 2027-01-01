import Langlands.Endoscopy.Transfer.Orbital

/-! # Matching for one auxiliary datum in the nonarchimedean case -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer

open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances

universe u

section Definitions
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G H J : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {N : NormData α θ} {E : Auxiliary θ φ}
  {D : Source α} {S : Stable E}

/-- Quotient of square roots of the full moving determinants. In the
twisted case the source includes moving toral directions omitted in
Kottwitz–Shelstad §4.5. -/
def deltaIV (α : G ≅ G) (E : Auxiliary θ φ) (δ : Regular φ) (p : Regular α) : ℂ :=
  sqrtDiscriminant α p.val / sqrtDiscriminant θ (E.project δ.val)

/-- Convert a factor in the MW convention to a coefficient of a raw, full-stabilizer
integral. The measures are unchanged. -/
def rawFactor (A : Factors N D S) (δ : Regular φ) (p : Regular α) : ℂ :=
  N.twistRoot * N.extend E A.Δ δ p.val * deltaIV α E δ p

/-- One term for each rational orbit in the matching locus. -/
def transferSum (D : Source α) (Δ : Regular φ → Regular α → ℂ) (δ : Regular φ)
    (R : N.Representatives E δ) (f : SchwartzBruhat (rationalPoints G)) : ℂ :=
  ∑ p ∈ R.reps, Δ δ p * sourceOrbital D p f

/-- Test every strongly ambient-regular row, including rows without rational matches.
Quantifying over all transversals makes the relation independent of any chosen family. -/
def MatchesWith (N : NormData α θ) (D : Source α) (S : Stable E)
    (Δ : Regular φ → Regular α → ℂ) (f : SchwartzBruhat (rationalPoints G))
    (g : E.testSpace S.χ) : Prop :=
  N.CompatibleMeasures D S ∧
  ∀ δ : N.rows E, Nonempty (N.Representatives E δ.val) ∧
    ∀ (R : N.Representatives E δ.val) (T : StableRepresentatives φ δ.val),
      stableOrbitalIntegral S δ.val T g = transferSum D Δ δ.val R f

/-- Single-datum matching in raw orbital integrals for the supplied MW factor. -/
def Matches (A : Factors N D S) (f : SchwartzBruhat (rationalPoints G))
    (g : E.testSpace S.χ) : Prop := MatchesWith N D S (rawFactor A) f g

end Definitions

/-- Conversion of both sides of the transfer identity and equivalence with the
normalized matching rows, for individual tests and for existence of matches. -/
def MatchingStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (G H J : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffine G.X.left] [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    (α : G ≅ G) (θ : H ≅ H) (φ : J ≅ J) (N : NormData α θ) (D : Source α)
    (E : Auxiliary θ φ) (S : Stable E) (A : Factors N D S), N.CompatibleMeasures D S →
    Nonempty (∀ δ : N.rows E, N.Representatives E δ.val) ∧
    (∀ p q : Regular φ, geometricConjugate φ p.val q.val →
      sqrtDiscriminant θ (E.project p.val) = sqrtDiscriminant θ (E.project q.val)) ∧
    ∀ (h : D.Converges) (k : S.Converges) (R : ∀ δ : N.rows E, N.Representatives E δ.val),
      (∀ (δ : N.rows E) (U : N.Representatives E δ.val) (T : StableRepresentatives φ δ.val)
          (f : SchwartzBruhat (rationalPoints G)) (g : E.testSpace S.χ),
        (S.tests k).orbital δ.val g = sqrtDiscriminant θ (E.project δ.val.val) *
          stableOrbitalIntegral S δ.val T g ∧
        (A.matching h k R).row δ f = sqrtDiscriminant θ (E.project δ.val.val) *
          transferSum D (rawFactor A) δ.val U f) ∧
      (∀ (f : SchwartzBruhat (rationalPoints G)) (g : E.testSpace S.χ),
        Matches A f g ↔ ∀ δ : N.rows E,
          (S.tests k).orbital δ.val g = (A.matching h k R).row δ f) ∧
      ((∀ f : SchwartzBruhat (rationalPoints G), ∃ g : E.testSpace S.χ, Matches A f g) ↔
        (A.matching h k R).ExistsMatches)

end Langlands.Endoscopy.Transfer
