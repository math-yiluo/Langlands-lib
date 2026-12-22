import Langlands.Endoscopy.Tempered.WeylLineTransport
import Langlands.Endoscopy.Classical.TitsEvenSpecialPullback

/-! # Weyl integrals on `SO_{2m+2}` moved to the matrix model

Let `u` be a Weyl lift for the parabolic `specialParabolic fullParabolicStatement s` of
`special m d`, and move it to the matrix model along `specialTransport_symm s`. If an
intertwining operator `T` is given by the Weyl integral of `u` for a measure `μ`, then the moved
operator is given by the Weyl integral of the moved lift for every measure that the homeomorphism
`u.transportQuotient` of Weyl quotients carries to `μ`. When the inducing representation of the
matrix-model Levi is smooth and that Levi has arbitrarily small compact open subgroups, the moved
operator is the only operator given by this Weyl integral.

The same holds at the point `0` of a line of inducing representations. A `Tempered.WeylLine` of
operators for `u` on `special m d` moves to one on the matrix model. If every section at `0`
lies in a flat family, then at `0` every `Tempered.WeylLine` for the moved lift on the same line,
with the same normalizing scalar, is the moved operator. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Langlands.Endoscopy.ClassicalTits.Even

open GenericIntertwining HarmonicAnalysis.SmoothWeakIntegral
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel (points standardParabolic)
open scoped Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints PadicFull

universe u v

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {m : ℕ} {d : F.Carrierˣ}

/-- An operator for `specialParabolic fullParabolicStatement s` given by the Weyl integral of
`u` for `μ` moves to an operator on the matrix model given by the Weyl integral of the moved
lift, for every measure `ν` that `u.transportQuotient` carries to `μ`. -/
theorem specialRealizes_transport (s : StandardFlag m d)
    {u : Lift (specialParabolic fullParabolicStatement s)
      (specialParabolic fullParabolicStatement s)}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    [MeasurableSpace u.domain] [BorelSpace u.domain]
    [MeasurableSpace (u.transport (specialTransport_symm s) (specialTransport_symm s)).domain]
    [BorelSpace (u.transport (specialTransport_symm s) (specialTransport_symm s)).domain]
    {π : Representation ℂ (specialParabolic fullParabolicStatement s).M V}
    {μ : Measure u.domain}
    {ν : Measure (u.transport (specialTransport_symm s) (specialTransport_symm s)).domain}
    (hq : MeasurePreserving
      (u.transportQuotient (specialTransport_symm s) (specialTransport_symm s)) ν μ)
    {T : ((specialParabolic fullParabolicStatement s).ind π).IntertwiningMap
      ((specialParabolic fullParabolicStatement s).ind (u.act π))}
    (hT : u.Realizes π μ T) :
    (u.transport (specialTransport_symm s) (specialTransport_symm s)).Realizes
      (π.comp (specialTransport_symm s).leviEquiv.toMonoidHom) ν
      (u.transportOperator (specialTransport_symm s) (specialTransport_symm s) π T) :=
  hT.transport hq

/-- An operator on the matrix model given by the Weyl integral of the moved lift for `ν` is the
moved operator, when the inducing representation is smooth and every open subgroup of the
matrix-model Levi contains a compact open subgroup. -/
theorem specialTransportOperator_eq_of_realizes (s : StandardFlag m d)
    {u : Lift (specialParabolic fullParabolicStatement s)
      (specialParabolic fullParabolicStatement s)}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    [MeasurableSpace u.domain] [BorelSpace u.domain]
    [MeasurableSpace (u.transport (specialTransport_symm s) (specialTransport_symm s)).domain]
    [BorelSpace (u.transport (specialTransport_symm s) (specialTransport_symm s)).domain]
    {π : Representation ℂ (specialParabolic fullParabolicStatement s).M V}
    {μ : Measure u.domain}
    {ν : Measure (u.transport (specialTransport_symm s) (specialTransport_symm s)).domain}
    (hq : MeasurePreserving
      (u.transportQuotient (specialTransport_symm s) (specialTransport_symm s)) ν μ)
    (hcofinal : ∀ K : OpenSubgroup (standardParabolic F (stableFlag s)).M,
      ∃ L : OpenSubgroup (standardParabolic F (stableFlag s)).M,
        IsCompact (L : Set (standardParabolic F (stableFlag s)).M) ∧ L ≤ K)
    (hπ : IsSmooth (π.comp (specialTransport_symm s).leviEquiv.toMonoidHom))
    {T : ((specialParabolic fullParabolicStatement s).ind π).IntertwiningMap
      ((specialParabolic fullParabolicStatement s).ind (u.act π))}
    (hT : u.Realizes π μ T)
    {R : ((standardParabolic F (stableFlag s)).ind
        (π.comp (specialTransport_symm s).leviEquiv.toMonoidHom)).IntertwiningMap
      ((standardParabolic F (stableFlag s)).ind
        ((u.transport (specialTransport_symm s) (specialTransport_symm s)).act
          (π.comp (specialTransport_symm s).leviEquiv.toMonoidHom)))}
    (hR : (u.transport (specialTransport_symm s) (specialTransport_symm s)).Realizes
      (π.comp (specialTransport_symm s).leviEquiv.toMonoidHom) ν R) :
    u.transportOperator (specialTransport_symm s) (specialTransport_symm s) π T = R :=
  Lift.transportOperator_eq_of_realizes hq hcofinal hπ hT hR

/-- At the point `0` of a line of inducing representations of the Levi of
`specialParabolic fullParabolicStatement s`, every `Tempered.WeylLine` on the matrix model for the
moved lift on the same line, with the same normalizing scalar, is the moved operator, if every
section at `0` lies in a flat family. -/
theorem specialWeylLine_transport_zero_eq (s : StandardFlag m d)
    {u : Lift (specialParabolic fullParabolicStatement s)
      (specialParabolic fullParabolicStatement s)}
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    [MeasurableSpace u.domain] [BorelSpace u.domain]
    [MeasurableSpace (u.transport (specialTransport_symm s) (specialTransport_symm s)).domain]
    [BorelSpace (u.transport (specialTransport_symm s) (specialTransport_symm s)).domain]
    {μ : Measure u.domain}
    {ν : Measure (u.transport (specialTransport_symm s) (specialTransport_symm s)).domain}
    (hq : MeasurePreserving
      (u.transportQuotient (specialTransport_symm s) (specialTransport_symm s)) ν μ)
    {π : ℂ → Representation ℂ (specialParabolic fullParabolicStatement s).M V}
    {R : ∀ z, ((specialParabolic fullParabolicStatement s).ind (π z)).IntertwiningMap
      ((specialParabolic fullParabolicStatement s).ind (u.act (π z)))}
    {T : ∀ z, ((standardParabolic F (stableFlag s)).ind
        ((π z).comp (specialTransport_symm s).leviEquiv.toMonoidHom)).IntertwiningMap
      ((standardParabolic F (stableFlag s)).ind
        ((u.transport (specialTransport_symm s) (specialTransport_symm s)).act
          ((π z).comp (specialTransport_symm s).leviEquiv.toMonoidHom)))}
    {K : Subgroup (special m d)} {L : Subgroup (points m d)} {z₀ : ℂ} {S : Set ℂ} {r : ℂ → ℂ}
    (hS : IsPreconnected S) (hz₀ : z₀ ∈ S) (h0 : 0 ∈ S) (hr : ∀ᶠ z in 𝓝[≠] z₀, r z ≠ 0)
    (hR : Tempered.WeylLine u μ π R K z₀ S r)
    (hT : Tempered.WeylLine (u.transport (specialTransport_symm s) (specialTransport_symm s)) ν
      (fun z => (π z).comp (specialTransport_symm s).leviEquiv.toMonoidHom) T L z₀ S r)
    (hπ : IsSmooth ((π 0).comp (specialTransport_symm s).leviEquiv.toMonoidHom))
    (hcofinal : ∀ A : OpenSubgroup (standardParabolic F (stableFlag s)).M,
      ∃ B : OpenSubgroup (standardParabolic F (stableFlag s)).M,
        IsCompact (B : Set (standardParabolic F (stableFlag s)).M) ∧ B ≤ A)
    (hL : ∀ k ∈ L, (specialEquiv F m d).symm k ∈ K)
    (hlifts : ∀ f₀ : (specialParabolic fullParabolicStatement s).sections (π 0),
      ∃ f : ∀ z, (specialParabolic fullParabolicStatement s).sections (π z),
        Flat (specialParabolic fullParabolicStatement s) K π f ∧ f 0 = f₀) :
    T 0 = u.transportOperator (specialTransport_symm s) (specialTransport_symm s) (π 0) (R 0) :=
  Tempered.WeylLine.transport_zero_eq hq hS hz₀ h0 hr hR hT hπ hcofinal hL hlifts

end Langlands.Endoscopy.ClassicalTits.Even
