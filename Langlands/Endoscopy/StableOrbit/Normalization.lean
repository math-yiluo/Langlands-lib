import Langlands.Endoscopy.StableOrbit.Orbital
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Normalization of orbital integrals by a common centralizer measure -/

namespace Langlands.Endoscopy.StableOrbit

open TwistedConjugacy MeasureTheory QuotientIntegration MulAction

universe u v w t

/-- The same centralizer measure, transported to each rational stabilizer
by the chosen geometric transporter, gives the quotient measures in `A`. -/
def IsNormalized {Γ : Type u} (G : Type v) {X : Type w} [Group Γ] [Group G]
    [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X] (x : fixedPoints Γ X)
    [TopologicalSpace (fixedGroup Γ G)] [IsTopologicalGroup (fixedGroup Γ G)]
    [MeasurableSpace (fixedGroup Γ G)] [BorelSpace (fixedGroup Γ G)]
    {T : Type t} [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [MeasurableSpace T] [BorelSpace T] (ι : T →* isotropy G x)
    (dg : Measure (fixedGroup Γ G)) (dt : Measure T) [dt.IsMulRightInvariant]
    (A : OrbitalFamily G x) : Prop :=
  ∀ c : RationalClasses G x,
    let g := (A.repr c).val
    let H := stabilizer (fixedGroup Γ G) (g • x.val)
    letI := A.measurableSpace c
    IsClosed (H : Set (fixedGroup Γ G)) ∧
    ∃ (hb : BorelSpace (LeftQuotient H)) (e : T ≃ₜ* H),
      (∀ a : T, (e a).val.val = g * (ι a).val * g⁻¹) ∧
      letI := hb
      letI := isMulRightInvariant_map e dt
      IsCompatible H dg (Measure.map e dt) (A.measure c)

/-- Changing rational representatives transports the quotient measures if
the common centralizer maps into the center of the geometric stabilizer. -/
def OrbitalTransportStatement : Prop :=
  ∀ (Γ : Type u) (G : Type v) (X : Type w) [Group Γ] [Group G]
    [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X] (x : fixedPoints Γ X)
    [TopologicalSpace (fixedGroup Γ G)] [IsTopologicalGroup (fixedGroup Γ G)]
    [LocallyCompactSpace (fixedGroup Γ G)]
    [MeasurableSpace (fixedGroup Γ G)] [BorelSpace (fixedGroup Γ G)]
    (T : Type t) [Group T] [TopologicalSpace T] [IsTopologicalGroup T]
    [MeasurableSpace T] [BorelSpace T] (ι : T →* isotropy G x),
    (∀ (a : T) (z : isotropy G x), Commute (ι a) z) →
    ∀ (dg : Measure (fixedGroup Γ G)) [dg.IsMulLeftInvariant]
      (dt : Measure T) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
      (A B : OrbitalFamily G x), IsNormalized G x ι dg dt A →
      IsNormalized G x ι dg dt B → IsTransported G x A B

end Langlands.Endoscopy.StableOrbit
