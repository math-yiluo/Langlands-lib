import Langlands.Endoscopy.Classification.AubertPacketRows
import Langlands.Endoscopy.SimultaneousTransfer.MatchingFinite
import Langlands.Endoscopy.SimultaneousTransfer.NormClass
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.StableConvergence
import Langlands.Endoscopy.SimultaneousTransfer.WeightedIntegrable
import Langlands.Endoscopy.SimultaneousTransfer.OrbitIntegrable
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance

/-! # Principal matching from normalized transfer factors -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts.Rational.MatchingData
open SimultaneousTransfer Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G T : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine T.X.left] [LocallyOfFiniteType T.X.hom] [IsAffineHom T.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl T) (Iso.refl T)} {S : Stable E}
    {N : NormData α (Iso.refl T)}

/-- Choose the rational transversals and derive both orbital integrability laws. -/
def ofFactors (A : Factors N P S) (h : N.CompatibleMeasures P S)
    (trivial : P.ω = 1) (ordinary : Ordinary S) : MatchingData N P S where
  factors := A
  compatible := h
  trivial := trivial
  ordinary := ordinary
  sourceConverges := P.convergence semisimpleOrbitProper weightedIntegrable
  targetConverges := stableConvergence semisimpleOrbitProper orbitIntegrable T T _ _ E S
  reps δ := (matchingFinite normClass G T T α _ _ P.finiteOrder N E δ).some

variable (M : MatchingData N P S)

/-- Covariance for the identity central translation gives independence of the
rational source representatives, as an equality of the whole row functionals. -/
theorem row_eq (R : ∀ δ : N.rows E, N.Representatives E δ.val) (δ : N.rows E) :
    (M.factors.matching M.sourceConverges M.targetConverges R).row δ =
      (M.factors.matching M.sourceConverges M.targetConverges M.reps).row δ := by
  have hc : geometricConjugate (Iso.refl T) (E.includeCenter 1 * δ.val.val) δ.val.val := by
    rw [map_one, one_mul]
    exact ⟨1, TwistedSpace.conj_one _ _⟩
  simpa only [map_one, inv_one, Units.val_one, one_smul] using
    matchingCovariance orbitalCharacter G T T α _ _ N P E S M.factors M.compatible
      M.sourceConverges M.targetConverges M.reps R δ δ 1 hc

/-- Test the principal matching relation with any complete list of rational
source classes on each row. -/
theorem matches_iff (R : ∀ δ : N.rows E, N.Representatives E δ.val)
    (f : SchwartzBruhat (rationalPoints G)) (t : SchwartzBruhat (rationalPoints T)) :
    M.Matches f t ↔ ∀ δ : N.rows E,
      (S.tests M.targetConverges).orbital δ.val (test M.ordinary t) =
        (M.factors.matching M.sourceConverges M.targetConverges R).row δ f := by
  simp only [Matches, M.row_eq R]

end Langlands.Endoscopy.Classification.PrincipalCuts.Rational.MatchingData
