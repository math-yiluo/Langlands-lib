import Langlands.Endoscopy.CoTempered.IntegralValue

/-! # The measure in the common-Levi comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Aubert.General MeasureTheory Plancherel Mixed Filter _root_.Topology
open Plancherel.StandardIntertwining HarmonicAnalysis.SmoothWeakIntegral

universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D E : Parabolic G} {w : Lift D E}
  {π : SmoothRep.{0,g,r} ℂ D.M}

namespace StandardIntegral

/-- Identity on representatives, changing the quotient by the original
radical to the quotient by the radical conjugated by the identity. -/
def leviChart (w : Lift D E) :
    QuotientSpace (U := D.N) w.pullback.N ≃ₜ WeylQuotient D.N w.pullback.N 1 :=
  ambientEquivQuotient (ContinuousMulEquiv.refl G) (by
    intro x
    change x ∈ D.N ↔ (1 : G)⁻¹ * x * (1 : G)⁻¹⁻¹ ∈ D.N
    simp) (fun _ => Iff.rfl)

omit [LocallyCompactSpace G] in
theorem leviChart_mk (w : Lift D E) (x : w.pullback.N) :
    leviChart w (Quotient.mk _ x) = Quotient.mk _ x := rfl

omit [LocallyCompactSpace G] in
theorem chart_comp (w : Lift D E) :
    w.transports_pullback.quotient ∘ leviChart w = chart w := by
  funext q
  induction q using Quotient.inductionOn with
  | h x => rfl

variable [MeasurableSpace (WeylQuotient D.N w.pullback.N 1)]
  [BorelSpace (WeylQuotient D.N w.pullback.N 1)] (I : StandardIntegral w π)

def leviMeasure : Measure (WeylQuotient D.N w.pullback.N 1) :=
  let := I.measurable
  I.ν.map (leviChart w)

theorem measure_eq [MeasurableSpace w.domain] [BorelSpace w.domain] :
    I.leviMeasure.map w.transports_pullback.quotient = I.measure := by
  let := I.measurable
  let := I.borel
  unfold leviMeasure measure
  rw [Measure.map_map w.transports_pullback.quotient.measurable (leviChart w).measurable,
    chart_comp]

theorem leviMeasure_eq_iff [MeasurableSpace w.domain] [BorelSpace w.domain]
    (μ : Measure (WeylQuotient D.N w.pullback.N 1)) :
    I.leviMeasure = μ ↔ I.measure = μ.map w.transports_pullback.quotient := by
  rw [← I.measure_eq]
  constructor
  · exact fun h => congrArg (Measure.map w.transports_pullback.quotient) h
  · intro h
    let e := w.transports_pullback.quotient
    have hh := congrArg (Measure.map e.symm) h
    rw [Measure.map_map e.symm.measurable e.measurable,
      Measure.map_map e.symm.measurable e.measurable] at hh
    simpa only [Homeomorph.symm_comp_self, Measure.map_id] using hh

/-- The integral before translation realizes the same-Levi value on
the same quotient that occurs in the meromorphic family. -/
theorem realizes_levi :
    D.toLevi.Realizes w.pullback π.representation I.leviMeasure I.sameLevi := by
  let := I.measurable
  let := I.borel
  intro f g
  let v := normalizedInductionLeviEquiv D.split D.closed I.source π f
  let H := integrand D.split D.closed w.pullback.N π g v
  refine ⟨fun y => H ((leviChart w).symm y), ?_, ?_⟩
  · intro y
    change H ((leviChart w).symm (Quotient.mk _ y)) =
      D.eval π.representation f ((1 : G)⁻¹ * (y : G) * g)
    rw [← leviChart_mk, Homeomorph.symm_apply_apply, inv_one, one_mul]
    rfl
  · apply (hasIntegral_map_equiv_iff (ρ := π.representation) (leviChart w).toMeasurableEquiv
      I.ν _ _).mpr
    change HarmonicAnalysis.SmoothWeakIntegral.HasIntegral π.representation I.ν
      (fun y => H ((leviChart w).symm (leviChart w y))) _
    simp only [Homeomorph.symm_apply_apply]
    exact I.integral v g

theorem eq_of_realizes (closed : IsClosed (D.M : Set G))
    {T : (D.ind π.representation).IntertwiningMap (w.pullback.toParabolic.ind π.representation)}
    (h : D.toLevi.Realizes w.pullback π.representation I.leviMeasure T) :
    I.sameLevi = T := by
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨F, hF, hi⟩ := I.realizes_levi f g
  exact hi.unique (compactCofinal closed) π.isSmooth
    ((hasWeylIntegral_iff_of_formula F hF).mp (h f g))

/-- Test the measure and the two normalization factors separately. -/
def MatchesMeasure (μ : Measure (WeylQuotient D.N w.pullback.N 1)) (s κ c : ℂ)
    (R : SameLeviFamily D.M π.representation) : Prop :=
  I.leviMeasure = μ ∧ s = κ * c ∧
    ∃ T, D.toLevi.Realizes w.pullback π.representation μ T ∧ R D.toLevi w.pullback = c • T

theorem scaled (closed : IsClosed (D.M : Set G))
    {μ : Measure (WeylQuotient D.N w.pullback.N 1)} {s κ c : ℂ}
    {R : SameLeviFamily D.M π.representation} (h : I.MatchesMeasure μ s κ c R) :
    s • I.sameLevi = κ • R D.toLevi w.pullback := by
  obtain ⟨rfl, rfl, T, ht, e⟩ := h
  rw [I.eq_of_realizes closed ht, e, mul_smul]

end StandardIntegral

namespace Series.IntegralData
variable {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}
  {A B : Series.{g,r,0} (Parameters b k) K}
  (I : A.IntegralData B)
  [MeasurableSpace (WeylQuotient A.D.N I.change.w.pullback.N 1)]
  [BorelSpace (WeylQuotient A.D.N I.change.w.pullback.N 1)]

/-- A scaled same-Levi family can be tested by its integral against a
fixed quotient measure and the scalar identity in the initial chamber. -/
theorem weyl_value_of_measure
    (J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p)) (κ c : Parameters b k → ℂ)
    {S : Set (LeviParabolic A.D.M)} (hs : A.D.toLevi ∈ S) (ht : I.change.w.pullback ∈ S)
    (hJ : SameLeviFamily.MeromorphicOn K.toSubgroup S A.mixedRep J)
    (hκ : AnalyticOnNhd ℂ κ Set.univ) (closed : IsClosed (A.D.M : Set G))
    (μ : Measure (WeylQuotient A.D.N I.change.w.pullback.N 1))
    (he : ∀ᶠ p in 𝓝 I.x, ∀ h : A.χ p ∈ I.Ω,
      (I.J ⟨A.χ p,h⟩).MatchesMeasure μ (I.scalar ⟨_,h⟩) (κ p) (c p) (J p)) :
    ∃ d : Parameters b k → ℂ, AnalyticOnNhd ℂ d Set.univ ∧ (∃ p, d p ≠ 0) ∧
      ∀ p, d p ≠ 0 → I.rational.den p ≠ 0 → I.arrow p = (I.change.value J κ p).op := by
  apply I.weyl_value J κ hs ht hJ hκ
  filter_upwards [he] with p hp
  intro h
  exact (I.J ⟨A.χ p,h⟩).scaled closed (hp h)

end Series.IntegralData
end Langlands.Endoscopy.CoTempered.MainDiagram
