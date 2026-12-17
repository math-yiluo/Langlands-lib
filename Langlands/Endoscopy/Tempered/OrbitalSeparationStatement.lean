import Langlands.Endoscopy.ActionOrbital
import Langlands.HarmonicAnalysis.UnitConjugation.PairingFourier

/-! # Separation of Fourier transforms of orbital integrals

The separation step of AGIKMS Appendix D.4 on the full space of Lie algebra tests.
-/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation
  QuotientIntegration MulAction ActionOrbital

universe f y g o

/-- Orbital integrals for pairwise distinct orbits remain independent after Fourier
transform. The measure on each stabilizer quotient must be nonzero and its image
on the ambient space finite on compact sets. -/
def OrbitalSeparationStatement : Prop :=
  ∀ {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {Y : Type y} [AddCommGroup Y] [Module F Y] [FiniteDimensional F Y]
    [TopologicalSpace Y] [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
    {β : LinearMap.BilinForm F Y} (hs : β.IsSymm) (hn : β.Nondegenerate)
    (μ : AdditiveHaarMeasure Y)
    (G : Type g) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G] [MulAction G Y] [ContinuousSMul G Y]
    {O : Type o} [Fintype O] (x : O → Y)
    [∀ i, MeasurableSpace (LeftQuotient (stabilizer G (x i)))]
    [∀ i, OpensMeasurableSpace (LeftQuotient (stabilizer G (x i)))]
    (ν : ∀ i, Measure (LeftQuotient (stabilizer G (x i))))
    [∀ i, IsFiniteMeasureOnCompacts ((ν i).map (orbitFunction G (x i) id))]
    (D : O → Distribution Y),
    (∀ i j, x i ∈ orbit G (x j) → i = j) → (∀ i, ν i ≠ 0) →
    (∀ i (φ : SchwartzBruhat Y), D i φ = orbitalIntegral G (x i) (ν i) φ) →
    LinearIndependent ℂ (fun i => (D i).comp (pairingFourierSB ψ hs hn μ))

end Langlands.Endoscopy.Tempered
