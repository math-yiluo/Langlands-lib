import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.WeylIntegrationData
import Langlands.GroupScheme.Reductive.GeneralLinear
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearIntegralCompactStatement
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing

/-! # Discriminant-weighted Schwartz majorants on the determinant window -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.BaseChange

open Aubert.General.RationalPointFamily GroupScheme HarishChandraSchwartz

attribute [local instance] rationalWeightsTopology

/-- The positive majorant in Clozel's discriminant-weighted estimate for `GL_n`, restricted to
one determinant window. The spherical function uses the standard integral compact and the
upper triangular minimal parabolic. The height uses the identity matrix representation. -/
def GeneralLinearSchwartzDiscriminantIntegrabilityStatement.{u} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) (hn : 0 < n),
    let X := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
    haveI : IsAffineHom X.X.hom :=
      GroupScheme.GeneralLinear.isAffineHom_groupScheme (Fin n) (CommRingCat.of F)
    haveI : Smooth X.X.hom := (isConnectedReductive_generalLinear F (Fin n)).smooth
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let K := (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)).integralPoints
    let i := GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
    let ν := GL.upperCocharacter F n
    let e := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F
    ∀ (hK : IsCompact (K : Set (rationalPoints X)))
      (hI : IsIwasawaPair (standardParabolicPoints i ν ∅) K)
      [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
      (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure],
      ∃ r : ℝ, IntegrableOn
        (fun g => (Real.sqrt
          (LocalField.residueNormalizedAbsoluteValue F (weylDiscriminant g)))⁻¹ *
          (rationalXi hK hI (e.symm g) *
            (1 + rationalHeight (F := F) (𝟙 X) (e.symm g)) ^ (-r)))
        (degreeWindow (determinantOrder F n) n 0) μG

end Langlands.BaseChange
