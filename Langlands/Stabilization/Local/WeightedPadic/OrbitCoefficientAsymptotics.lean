import Langlands.Stabilization.Local.WeightedPadic.OrbitCartanWindow
import Langlands.Stabilization.Local.WeightedPadic.OrbitMatrixRealization

/-! # Cartan truncation of smooth weighted coefficient integrals -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
open HarishChandraSchwartz HarishChandraSchwartz.RationalSemistandard
open HarishChandraSchwartz.RationalSourceFourierData Plancherel
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv
  rationalInducedNonarchimedean rationalInducedSecondCountable

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

open OrbitBasis

/-- The twisted diagonal coefficient integral with an arbitrary smooth amplitude. -/
def orbitWeightedCoefficient {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (X : SourceSpace F)
    (s : RationalSourceFourierData.{0,0} X.G)
    (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)
    (u w : Picture X s t) (B : Parameter X s t → ℂ)
    (q : rationalPoints X.G ⧸ fixedCenter X) : ℂ :=
  ∫ z, B z * ((X.D.ω q.out : ℂ) *
    star (density X s t z * coefficient X s t u w q.out z)) ∂measure X s t

/-- Rapid polynomial-exponential asymptotics on the apartment lattice for
smooth weighted coefficient integrals, without an auxiliary cutoff. -/
def OrbitCoefficientAsymptotics : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (X : SourceSpace F),
    AdmissibleCharacter X → ∀ (m : OrbitMeasure X.D.dg (fixedCenter X)) (C : OrbitCartan X)
      (s : RationalSourceFourierData.{0,0} X.G)
      (t : RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar)
      (u w : Picture X s t) (B : Parameter X s t → ℂ), IsSmoothFiniteTorusFunction B →
      letI : MeasurableSpace (rationalPoints X.G ⧸ fixedCenter X) := borel _
      let e := Induction.quotientInversion (fixedCenter X)
      let J := orbitWeightedCoefficient X s t u w B
      ∀ k : ℕ, (∀ x, IntegrableOn J (C.frame.full k x) (m.ν.map e)) ∧
        ∃ p : AddChar (Fin C.frame.d → ℤ) ℂ →₀ MvPolynomial (Fin C.frame.d) ℂ,
          (∀ χ ∈ p.support, ∀ y, ‖χ y‖ = 1) ∧
          ∀ (x : Fin C.frame.d → ℤ) (r : ℕ), Tendsto (fun n : ℕ =>
            let y := x + n • C.frame.v
            (n : ℂ) ^ r * ((∫ q in C.frame.full k y, J q ∂m.ν.map e) -
              ∑ χ ∈ p.support, χ y * MvPolynomial.eval (fun l => (y l : ℂ)) (p χ)))
            atTop (𝓝 0)

#check orbitWeightedCoefficient
#check OrbitCoefficientAsymptotics

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
