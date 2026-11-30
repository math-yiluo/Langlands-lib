import Langlands.BaseChange.CentralQuotientWindowMeasure
import Langlands.BaseChange.GeneralLinearSchwartzWeights
import Langlands.BaseChange.OrdinaryWeylOrbit
import Langlands.BaseChange.WeylDiscriminantTopology
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearIntegralCompactStatement
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights
import Langlands.Representation.Aubert.General.GeneralLinearRationalIndexing

/-! # Discriminant-normalized Schwartz orbital integrals on a determinant window -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal ValuativeRel

namespace Langlands.BaseChange

open Aubert.General.RationalPointFamily GroupScheme HarishChandraSchwartz QuotientIntegration

attribute [local instance] rationalWeightsTopology
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- Clozel's uniform bound for the normalized orbital integral of the positive spherical
majorant on each rational maximal torus of `GL_n`, restricted to the determinant window. -/
def GeneralLinearSchwartzOrbitalBoundStatement.{u} : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    let X := GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
    haveI : IsAffineHom X.X.hom :=
      GroupScheme.GeneralLinear.isAffineHom_groupScheme (Fin n) (CommRingCat.of F)
    haveI : Smooth X.X.hom := (isConnectedReductive_generalLinear F (Fin n)).smooth
    let K := (GroupScheme.GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)).integralPoints
    let i := GroupScheme.GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
    let ν₀ := GL.upperCocharacter F n
    let e := GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv n F
    ∀ (hK : IsCompact (K : Set (rationalPoints X)))
      (hI : IsIwasawaPair (standardParabolicPoints i ν₀ ∅) K)
      [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
      (μG : Measure (GeneralLinear n F)) [μG.IsHaarMeasure]
      (T : WeylTorus F n) (μT : Measure T.val) [μT.IsHaarMeasure] [μT.IsMulRightInvariant]
      (ν : Measure (LeftQuotient T.val)), IsCompatible T.val μG μT ν →
      ∃ r C : ℝ, 0 ≤ r ∧ 0 ≤ C ∧ ∀ t : T.regularPoints,
        t.val.val ∈ degreeWindow (determinantOrder F n) n 0 →
          ENNReal.ofReal (Real.sqrt (T.discriminantWeight t : ℝ)) *
            (∫⁻ q, ENNReal.ofReal
              (rationalXi hK hI (e.symm (T.ordinaryOrbitMap (q, t))) *
                (1 + matrixHeight F n (T.ordinaryOrbitMap (q, t))) ^ (-r)) ∂ν) ≤
            ENNReal.ofReal C

end Langlands.BaseChange
