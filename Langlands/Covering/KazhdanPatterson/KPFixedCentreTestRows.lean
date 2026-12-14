import Langlands.Covering.KazhdanPatterson.KPFixedCentreInterpolation
import Langlands.BaseChange.SupercuspidalEllipticPseudoCoefficient
import Langlands.JacquetLanglands.DivisionMatching

/-! # Preserving auxiliary traces under the two ordinary test restrictions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands TraceFormula
open scoped Classical

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r : ℕ}
    [m : MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
    {I : Type} {W : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    {ρ : ∀ i, Representation ℂ (GeneralLinear r F) (W i)} {ha : ∀ i, IsAdmissible (ρ i)}
    {μ : Measure (GeneralLinear r F)} [μ.IsHaarMeasure]
    {χ : Subgroup.center (GeneralLinear r F) →* ℂˣ} {f : I → SchwartzBruhat (GeneralLinear r F)}

/-- A function realizing the row of ordinary traces for the selected member
on `A`, with the local restrictions at the first (`p`) or second (`q`) place. -/
def RealizesKPTraceRow (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ (GeneralLinear r F) (W i)) (ha : ∀ i, IsAdmissible (ρ i))
    (t : I) (A : Set I) (p q : Prop) (g : SchwartzBruhat (GeneralLinear r F)) : Prop :=
  HasVanishingNonEllipticOrbitalIntegrals g ∧ (p → IsGLSupercuspForm g) ∧
  (q → ∀ x, ¬ IsRegularSemisimple x → g x = 0) ∧
  ∀ i ∈ A, Character.distribution μ (ρ i) (ha i) g =
    if Nonempty ((ρ i).Equiv (ρ t)) then 1 else 0

/-- At the first place a supercuspidal member admits a supercusp form
realizing the whole row, with no restriction on the other members beyond
irreducibility, admissibility and the common central character. -/
theorem exists_kpSupercuspTraceRow (hr : 0 < r)
    (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ (GeneralLinear r F) (W i)) (ha : ∀ i, IsAdmissible (ρ i))
    (hi : ∀ i, (ρ i).IsIrreducible) (hz : ∀ i, HasCentralCharacterRep (ρ i) χ)
    (t : I) (ht : GeneralLinear.IsSupercuspidal (ρ t)) :
    ∃ g, RealizesKPTraceRow μ ρ ha t Set.univ True False g := by
  have hm : m = borel (GeneralLinear r F) := BorelSpace.measurable_eq
  subst m
  let : MeasurableSpace (GeneralLinear r F) := borel _
  have : BorelSpace (GeneralLinear r F) := ⟨rfl⟩
  obtain ⟨g, hc, h₁, h₀⟩ := SupercuspidalCutoff.exists_cuspForm_pseudoCoefficient.{0,0,0}
    μ hr (ρ t) ht (hi t) (hz t)
  have hv := cuspFormOrbitalVanishing F r hr μ g hc
  refine ⟨g, hasVanishingNonEllipticOrbitalIntegrals_of_compatible μ hv,
    fun _ B hB ν hν => (hc B hB ν hν).2, fun h => h.elim, ?_⟩
  intro i _
  split_ifs with he
  · rw [Character.distribution_eq_of_equiv μ (ha i) (ha t) he.some]
    exact h₁
  · exact h₀ (ρ i) (ha i) (hi i) (hz i) (not_nonempty_iff.mp he)

omit [CharZero F] [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)] in
/-- Regular elliptic support gives the orbital condition for every allowed
quotient measure because the entire orbit of a nonelliptic element is avoided. -/
theorem kpVanishing_of_ellipticSupport {g : GeneralLinear r F → ℂ}
    (hg : IsEllipticSupported g) : HasVanishingNonEllipticOrbitalIntegrals g := by
  intro x _ hn ν _ _
  unfold orbitalIntegral twistedOrbitalIntegral
  apply integral_eq_zero_of_ae
  apply Filter.Eventually.of_forall
  intro q
  induction q using Quotient.inductionOn with
  | h y =>
    change g (y⁻¹ * x * y) = 0
    exact Classical.byContradiction fun h => hn ((JacquetLanglands.isRegularElliptic_conj_iff y x).mp (hg _ h))

/-- At the second place a test supported on the regular elliptic set
realizes the row on any subset involving only finitely many types. -/
theorem IsKPAuxiliaryPseudoFamily.exists_regularTraceRow (hr : 0 < r)
    (h : IsKPAuxiliaryPseudoFamily μ ρ ha χ f) (hi : ∀ i, (ρ i).IsIrreducible)
    (t : I) (A : Set I)
    (hfin : ∃ S : Finset I, ∀ i ∈ A, ∃ j ∈ S, Nonempty ((ρ i).Equiv (ρ j))) :
    ∃ g : SchwartzBruhat (GeneralLinear r F), IsEllipticSupported g ∧ RealizesKPTraceRow μ ρ ha t A False True g := by
  obtain ⟨S, hS⟩ := hfin
  obtain ⟨g, hg, he⟩ := exists_kpEllipticTest_sameTraces (I := S) hr μ (fun i => ρ i.1)
    (fun i => ha i.1) (fun i => hi i.1) (h.1 t).2
  refine ⟨g, hg, kpVanishing_of_ellipticSupport hg, fun h => h.elim,
    fun _ x hx => Classical.byContradiction fun hn => hx (hg.isRegularSupported x hn), ?_⟩
  intro i hiA
  obtain ⟨j, hj, ⟨u⟩⟩ := hS i hiA
  rw [← h.2 t i, Character.distribution_eq_of_equiv μ (ha i) (ha j) u]
  exact he ⟨j, hj⟩

end Langlands.KazhdanPatterson
