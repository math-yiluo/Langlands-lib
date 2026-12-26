import Langlands.Stabilization.Singular.HyperspecialDescent
import Langlands.TraceFormula.RigidOrbitalIntegral
import Langlands.TraceFormula.Local.UntwistedSpecialization

/-! # The normalized orbital integral of the hyperspecial unit -/

noncomputable section
open MeasureTheory Langlands.QuotientIntegration Langlands.TraceFormula
open scoped Classical

namespace Langlands.Stabilization.Singular
set_option autoImplicit false

universe u v w r

/-- Corollary 7.3 from integral conjugacy upstairs and the central translation
conditions. In the contributing orbit the measure on `J` is normalized on
the transport of `I ∩ K` by one rational conjugator. -/
def HyperspecialUnitStatement : Prop :=
  ∀ {H : Type u} [Group H] {G : Type v} [Group G] {D : Type w} [Group D]
    {A : Type r} [Group A] (π : H →* G) (ι : H →* D) (v : H →* A)
    [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (L : Subgroup H) (K : OpenSubgroup G) (δ : H), δ ∈ L →
    Function.Surjective π → (∀ z, π z = 1 → ∀ h, z * h = h * z) →
    L.map π = K.toSubgroup → L ≤ v.ker → π.ker ⊓ v.ker ≤ L →
    (∀ z : H, (∃ a : D, a⁻¹ * ι δ * a = ι z) → v z = 1) →
    (∀ z ∈ L, (∃ a : D, a⁻¹ * ι δ * a = ι z) → ∃ l ∈ L, l⁻¹ * δ * l = z) →
    IsCompact (K : Set G) →
    ∀ (y : G), y ∈ projectedClass π ι δ →
    ∀ (J : Subgroup G) (hJ : J ≤ twistedCentralizer (MonoidHom.id G) y),
    IsClosed (J : Set G) →
    ∀ [MeasurableSpace J] [BorelSpace J]
      [MeasurableSpace (LeftQuotient J)] [BorelSpace (LeftQuotient J)]
      (dg : Measure G) [dg.IsHaarMeasure] [dg.Regular]
      (dj : Measure J) [dj.IsHaarMeasure] [dj.Regular] [dj.IsMulRightInvariant]
      (ν : Measure (LeftQuotient J)), IsCompatible J dg dj ν →
      dg (K : Set G) = 1 →
      ((∃ t : G, t⁻¹ * y * t = π δ) →
        ∃ t : G, t⁻¹ * y * t = π δ ∧
          (∀ i : G, i ∈ projectedCentralizer π δ ↔ t * i * t⁻¹ ∈ J) ∧
          dj {j : J | t⁻¹ * (j : G) * t ∈ K} = 1) →
      let Φ := Local.conjugationOrbit y (H := J) (by rwa [← twistedCentralizer_id])
        ((K : Set G).indicator (fun _ => 1))
      Integrable Φ ν ∧
        (∫ q, Φ q ∂ν) = if ∃ t : G, t⁻¹ * y * t = π δ then 1 else 0

end Langlands.Stabilization.Singular
