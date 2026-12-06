import Langlands.Algebra.CentralSimpleReducedTrace
import Langlands.BaseChange.OrbitalIntegral
import Langlands.Galois.Local.AbsoluteDefinitions
import Langlands.HarmonicAnalysis.Bicharacter.SelfDualMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier
import Langlands.HarmonicAnalysis.UnitConjugation.RegularOrbitalVanishing
import Langlands.HarmonicAnalysis.UnitConjugation.UnitHaarDensity

/-! # The value at zero from elliptic orbital germs on inner forms -/

noncomputable section

open MeasureTheory Langlands.CentralSimple Langlands.QuotientIntegration
open scoped NNReal ENNReal TensorProduct

namespace Langlands.HarmonicAnalysis.UnitConjugation

universe u

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

/-- The unit Haar normalization induced by the self-dual reduced-trace measure on the algebra. -/
def reducedTraceUnitHaar (F A : Type u) [Field F] [TopologicalSpace F]
    [Ring A] [Algebra F A] [FiniteDimensional F A] [Algebra.IsCentral F A] [IsSimpleRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [LocallyCompactSpace A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] [MeasurableSpace Aˣ]
    (ψ : UnitaryAdditiveCharacter F) : Measure Aˣ :=
  ((selfDualMeasure (pairingCharacter ψ (reducedTracePairing F A))).comap Units.val).withDensity
    (fun g => ((distribHaarChar A g : ℝ≥0) : ℝ≥0∞)⁻¹)

/-- Equality of regular orbital integrals sufficiently far along two rays in a common
elliptic torus forces the values at zero to agree up to the inner-form sign.
The ambient measures use one trace character and the stabilizer measures use one torus Haar. -/
def InnerFormEllipticGermIdentityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (A B : Type u) [Ring A] [Ring B] [Algebra F A] [Algebra F B]
    [FiniteDimensional F A] [FiniteDimensional F B]
    [Algebra.IsCentral F A] [Algebra.IsCentral F B] [IsSimpleRing A] [IsSimpleRing B]
    [TopologicalSpace A] [TopologicalSpace B] [IsModuleTopology F A] [IsModuleTopology F B]
    [LocallyCompactSpace A] [LocallyCompactSpace B] [T2Space A] [T2Space B]
    [MeasurableSpace A] [MeasurableSpace B] [BorelSpace A] [BorelSpace B]
    [MeasurableSpace Aˣ] [MeasurableSpace Bˣ] [BorelSpace Aˣ] [BorelSpace Bˣ],
    letI : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
    letI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
    letI : ContinuousSMul F A := IsModuleTopology.toContinuousSMul F A
    letI : ContinuousSMul F B := IsModuleTopology.toContinuousSMul F B
    letI : NontriviallyNormedField F := LocalGalois.localNormedField F
    ∀ (n m : ℕ) (D : Type u) [DivisionRing D] [Algebra F D],
      Nonempty (A ≃ₐ[F] Matrix (Fin n) (Fin n) F) →
      Nonempty (B ≃ₐ[F] Matrix (Fin m) (Fin m) D) →
      reducedDegree F B = n →
      ∀ (T : Type u) [Field T] [Algebra F T] [FiniteDimensional F T]
        [TopologicalSpace T] [IsModuleTopology F T] [MeasurableSpace Tˣ] [BorelSpace Tˣ],
        Module.finrank F T = n →
        ∀ (iA : T →ₐ[F] A) (iB : T →ₐ[F] B) (a b : T),
          Algebra.adjoin F ({a} : Set T) = ⊤ → Algebra.adjoin F ({b} : Set T) = ⊤ →
          ∀ (t : Fˣ), ‖(t : F)‖ < 1 →
          ∀ (ψ : UnitaryAdditiveCharacter F) (μT : Measure Tˣ) [μT.IsHaarMeasure],
            let X := iA a
            let Y := iB b
            let CA := conjugationCentralizer X
            let CB := conjugationCentralizer Y
            ∀ (μCA : Measure CA) [μCA.IsHaarMeasure] [μCA.IsMulRightInvariant]
              (μCB : Measure CB) [μCB.IsHaarMeasure] [μCB.IsMulRightInvariant]
              (νA : Measure (LeftQuotient CA)) (νB : Measure (LeftQuotient CB)),
              IsCompatible CA (reducedTraceUnitHaar F A ψ) μCA νA →
              IsCompatible CB (reducedTraceUnitHaar F B ψ) μCB νB →
              μCA.map Subtype.val = μT.map (Units.map iA.toMonoidHom) →
              μCB.map Subtype.val = μT.map (Units.map iB.toMonoidHom) →
              ∀ (hA : OrbitalIntegralConverges X νA) (hB : OrbitalIntegralConverges Y νB)
                (fA : SchwartzBruhat A) (fB : SchwartzBruhat B),
                (∀ᶠ k : ℕ in Filter.atTop,
                  orbitalDistribution X νA hA (scalarDilation (t⁻¹ ^ (2 * k)) fA) =
                    orbitalDistribution Y νB hB (scalarDilation (t⁻¹ ^ (2 * k)) fB)) →
                fA 0 = (-1 : ℂ) ^ ((n : ℤ) - m) * fB 0

end Langlands.HarmonicAnalysis.UnitConjugation
