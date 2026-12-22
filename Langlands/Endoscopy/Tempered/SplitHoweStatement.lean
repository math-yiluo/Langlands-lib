import Langlands.Endoscopy.Tempered.SplitOrbitIsolationStatement
import Langlands.Endoscopy.Tempered.LocalHoweStatement

/-! # Local Fourier bounds for split symplectic and odd orthogonal characters -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.SplitBC
open Filter MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Tempered

universe v

/-- Equivariance on overlaps, invariance of the trace form, and the two Howe
bounds for the local Fourier extensions used in the character expansion. -/
def SplitHoweStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (b : Family) (n : ℕ),
    let G := points b n F
    let Y := lieSpace b n F
    letI := adjointAction b n F
    letI := continuousAdjointAction b n F
    ∀ (e : OpenPartialHomeomorph Y G) (β : LinearMap.BilinForm F Y),
    0 ∈ e.source → (∀ x ∈ e.source, (e x).val.val = NormedSpace.exp x.val) →
    (∃ c : Fˣ, β = (c : F) • lieTrace b n F) →
    (∀ (g : G) x, x ∈ e.source → g • x ∈ e.source → e (g • x) = g * e x * g⁻¹) ∧
    (∀ (g : G) x y, β (g • x) (g • y) = β x y) ∧
    ∀ [IsModuleTopology F Y] [MeasurableSpace Y] [BorelSpace Y]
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

end Langlands.Endoscopy.SplitBC
