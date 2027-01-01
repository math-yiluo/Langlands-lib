import Langlands.Stabilization.Local.WeightedPadic.OpposedJacquet
import Langlands.Representation.Exponents.NormalizedExponentAnalyticTemperedStatement
import Langlands.Representation.Exponents.LeviJacquetFiniteLengthStatement
import Langlands.Representation.Plancherel.RationalTwistStabilizer
import Langlands.Representation.Category.Subquotients

/-! # Ordinary constituents sufficient for opposed twisted Jacquet spectra -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open Aubert.General Aubert.General.RepresentedParabolic
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}

/-- The ordinary normalized Jacquet module on rational points of the Levi source. -/
abbrev ordinaryJacquet (Q : SourceLevi M N) (τ : TemperedOmega.{u} M) :
    SmoothRep.{0,0,u} ℂ (rationalPoints N.G) :=
  letI : NonarchimedeanGroup (rationalPoints M.G) := Plancherel.rationalPoints_nonarchimedeanGroup M.G
  (leviJacquetFunctor Q.L.incl Q.L.levi Q.L.radical Q.L.parabolic
    Q.L.unipotent Q.L.rational Q.L.decomposition).obj τ.π

/-- Scalar action with scalar in the specified set. -/
def ActsIn (z : Subgroup.center (rationalPoints N.G)) (s : Set ℂ)
    (B : SmoothRep.{0,0,u} ℂ (rationalPoints N.G)) : Prop :=
  ∃ c ∈ s, ∀ v, B.representation z.val v = c • v

/-- On one side each ordinary factor is tempered or contracts. On the other
side all factors have noncontracting scalar. -/
def OrdinaryExponents : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {M N : SourceSpace F},
    AdmissibleCharacter M → AdmissibleCharacter N → ∀ (Q : SourceLevi M N),
    Lie.dimension N.G < Lie.dimension M.G →
    letI : NonarchimedeanGroup (rationalPoints N.G) :=
      Plancherel.rationalPoints_nonarchimedeanGroup N.G
    ∃ (R : SourceLevi M N) (z : Subgroup.center (rationalPoints N.G)), SameLevi Q R ∧
      ∀ τ : TemperedOmega.{u} M, τ.π.IsIrreducible →
      ∀ B : SmoothRep.{0,0,u} ℂ (rationalPoints N.G), B.IsAdmissible → B.IsIrreducible →
      (SmoothRep.IsSubquotient B (ordinaryJacquet Q τ) →
        IsNormalizedExponentTempered N.D.reductive B ∨ ActsIn z {c | ‖c‖ < 1} B) ∧
      (SmoothRep.IsSubquotient B (ordinaryJacquet R τ) → ActsIn z {c | 1 ≤ ‖c‖} B)

/-- Finite-length twisted trace decomposition reduces the spectral comparison
to ordinary irreducible subquotients. -/
def ConstituentReduction : Prop := OrdinaryExponents.{u} → OpposedExponents.{u}

#check ordinaryJacquet
#check ActsIn
#check OrdinaryExponents
#check ConstituentReduction

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
