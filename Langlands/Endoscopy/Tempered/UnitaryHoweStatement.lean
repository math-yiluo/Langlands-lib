import Langlands.Endoscopy.Generic.AdjointChart
import Langlands.Endoscopy.Tempered.LocalHoweStatement

/-! # Local Fourier bounds for unitary characters -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.UnitaryRegular
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered Generic QuasiSplitUnitary TraceCartan

universe v

/-- For an exponential chart and invariant pairing, the Fourier extension of
an irreducible admissible character satisfies the two local Howe bounds
whenever the dilations have lattice invariance. -/
def UnitaryHoweStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ),
    letI := LocalField.FiniteExtension.normedField F (Extension a)
    let G := groupOf (conjugation a) n
    let Y := lieSpace a n
    letI := unitaryLinearAdjoint a n
    ∀ (e : OpenPartialHomeomorph Y G) (β : LinearMap.BilinForm F Y),
    0 ∈ e.source → e 0 = 1 → (∀ x ∈ e.source, (e x).val.val = NormedSpace.exp x.val) →
    (∀ (g : G) x y, β (g • x) (g • y) = β x y) →
    ∀ [SMulCommClass G F Y] [ContinuousSMul G Y]
      [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
      [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (ψ : UnitaryAdditiveCharacter F) (hs : β.IsSymm) (hn : β.Nondegenerate)
      (dY : AdditiveHaarMeasure Y) (t : ℕ → Fˣ)
      {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
      (hπ : IsAdmissible π) (Q : Distribution Y),
      Tendsto (fun k => (t k : F)) atTop (𝓝 0) → π.IsIrreducible →
      (∀ (φ : SchwartzBruhat Y) f, InChart e φ f →
        Character.distribution μ π hπ f = Q (pairingFourierSB ψ hs hn dY φ)) →
      let R k := dilateDistribution (t k ^ 2) Q
      LatticeInvariance G R → LocalHoweBounds {x : Y | IsNilpotent x.val} R

end Langlands.Endoscopy.UnitaryRegular
