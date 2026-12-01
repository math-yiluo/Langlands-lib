import Langlands.BaseChange.GeneralLinearSchwartzOrbitalBoundStatement

/-! # Discriminant-normalized Schwartz orbital integrals with a logarithmic loss -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ENNReal ValuativeRel

namespace Langlands.BaseChange

open Aubert.General.RationalPointFamily GroupScheme HarishChandraSchwartz QuotientIntegration

attribute [local instance] rationalWeightsTopology
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

/-- The normalized orbital integral of the positive spherical majorant on each rational
maximal torus of `GL_n`, restricted to the determinant window, grows at most like a power of
`1 + |log |D(t)||`. -/
def GeneralLinearSchwartzOrbitalLogBoundStatement.{u} : Prop :=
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
      ∃ (r C : ℝ) (N : ℕ), 0 ≤ r ∧ 0 ≤ C ∧ ∀ t : T.regularPoints,
        t.val.val ∈ degreeWindow (determinantOrder F n) n 0 →
          ENNReal.ofReal (Real.sqrt (T.discriminantWeight t : ℝ)) *
            (∫⁻ q, ENNReal.ofReal
              (rationalXi hK hI (e.symm (T.ordinaryOrbitMap (q, t))) *
                (1 + matrixHeight F n (T.ordinaryOrbitMap (q, t))) ^ (-r)) ∂ν) ≤
            ENNReal.ofReal
              (C * (1 + |Real.log (T.discriminantWeight t : ℝ)|) ^ N)

/-- The uniform normalized bound implies the bound with a logarithmic loss, with exponent
`N = 0`. -/
theorem generalLinearSchwartzOrbitalLogBound_of_orbitalBound
    (h : GeneralLinearSchwartzOrbitalBoundStatement.{u}) :
    GeneralLinearSchwartzOrbitalLogBoundStatement.{u} := by
  intro F _ _ _ _ _ n hn X K i ν₀ e hK hI _ _ μG _ T μT _ _ ν hcompat
  obtain ⟨r, C, hr, hC, hbound⟩ := h F n hn hK hI μG T μT ν hcompat
  refine ⟨r, C, 0, hr, hC, fun t ht => ?_⟩
  simpa only [pow_zero, mul_one] using hbound t ht

end Langlands.BaseChange
