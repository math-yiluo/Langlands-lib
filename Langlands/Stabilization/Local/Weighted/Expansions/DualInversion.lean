import Langlands.Stabilization.Local.Weighted.Expansions.DualCosets
import Langlands.Stabilization.Local.Weighted.Expansions.TwistIntegral

/-! # From twists of the ambient test to inversion along the height torus -/

noncomputable section

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory Spectral
open scoped Spectral

/-- Evaluate the inner dual integral in III.2.6 using twists of the representation.
The action of a common compact level supplies uniform support in the dual variable. -/
def DualInversionStatement : Prop :=
  ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {Λ : AddSubgroup V}
    (A : TwistAxes Λ) [TopologicalSpace A.D] [IsTopologicalGroup A.D]
    [T2Space A.D] [LocallyCompactSpace A.D] [TotallyDisconnectedSpace A.D]
    [SecondCountableTopology A.D] [MeasurableSpace A.D] [BorelSpace A.D]
    [MeasurableSpace (PontryaginDual A.D)] [BorelSpace (PontryaginDual A.D)]
    {μ : Measure A.D} {ν : Measure (PontryaginDual A.D)} [μ.IsHaarMeasure] [ν.IsHaarMeasure],
    IsDualHaar μ ν → A.volume = μ.real (A.C : Set A.D) →
    ∀ (ho : IsOpen (A.C : Set A.D)), IsCompact (A.C : Set A.D) →
    ∀ (w : A.U → PontryaginDual A.D), Measurable w →
    (let L := (dualLevel (⟨A.C, ho⟩ : OpenSubgroup A.D) : Set (PontryaginDual A.D))
     Set.range w = L ∧ ν.restrict L = ν L • A.du.map w) →
    ∀ (K : OpenSubgroup A.D), K.toSubgroup ≤ A.C →
    ∀ (x : Λ) (F : A.Q → PontryaginDual A.D → ℂ) (J : A.Character → RealTorus Λ → ℂ),
    (∀ q, Continuous (F q)) →
    (∀ χ, Integrable (fun t => phase (-x) t * J χ t) A.dt) →
    (∀ u, A.fibrePhase u = (w u A.d : ℂ)⁻¹) →
    (∀ u, (w u A.d : ℂ)⁻¹ = phase (-x) (A.vertical u)) →
    (∀ χ : A.Character, ∀ z : A.C, z.val ∈ K → ∀ t, (χ z : ℂ) * J χ t = J χ t) →
    (∀ χ : A.Character, Continuous χ → ∃ κ : PontryaginDual A.D,
      (∀ y, (κ y : ℂ) = (A.extend χ y : ℂ)) ∧
      ∀ q u, F q (κ * w u) = J χ (A.lift q + A.vertical u)) →
    (∀ q, Integrable (fun ξ => F q ξ * (ξ A.d : ℂ)⁻¹) ν) ∧
    A.Inversion x (fun q => ∫ ξ, F q ξ * (ξ A.d : ℂ)⁻¹ ∂ν) J

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.DualInversionStatement
