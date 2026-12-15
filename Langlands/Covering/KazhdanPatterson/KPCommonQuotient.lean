import Langlands.Covering.KazhdanPatterson.KPOrbitalMatchComposition
import Langlands.Covering.KazhdanPatterson.KPSliceOrbitalMatch
import Langlands.Analysis.Local.QuotientInvariantComparison

/-! # Matched orbital integrals on a common quotient -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration HarmonicAnalysis UnitConjugation

variable {F R : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Ring R] [Algebra F R] [FiniteDimensional F R]
  [TopologicalSpace R] [IsTopologicalRing R]

/-- The integral written using representatives of a given quotient. For the
centralizer of `x`, the integrand is independent of these representatives. -/
def kpOrbitOnQuotient (H : Subgroup Rˣ) [MeasurableSpace (LeftQuotient H)]
    (ν : Measure (LeftQuotient H)) (x : R) (f : R → ℂ) : ℂ :=
  ∫ q, f (((Quotient.out q)⁻¹).val * x * (Quotient.out q).val) ∂ν

omit [IsTopologicalRing R] in
private theorem orbit_eq {x : R} [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
    {ν : Measure (LeftQuotient (conjugationCentralizer x))} (hc : OrbitalIntegralConverges x ν)
    (f : SchwartzBruhat R) :
    orbitalDistribution x ν hc f = kpOrbitOnQuotient _ ν x f := by
  rw [orbitalDistribution_apply, kpOrbitOnQuotient]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
  exact congrArg (orbitalIntegrand x f) (Quotient.out_eq q).symm

variable [MeasurableSpace Rˣ] [BorelSpace Rˣ] [CharZero F] [IsSemisimpleRing R]
  [IsModuleTopology F R] {μ : Measure Rˣ} [μ.IsHaarMeasure]
  {x y : R} {f g : SchwartzBruhat R}

omit [μ.IsHaarMeasure] in
private theorem orbit_pair [LocallyCompactSpace Rˣ] [T2Space R]
    (h : KPOrbitalMatchVia (AlgHom.id F R) μ μ g f x y)
    (hx : x ∈ regularSet F R) (hy : y ∈ regularSet F R)
    (H : Subgroup Rˣ) (ex : conjugationCentralizer x = H) (ey : conjugationCentralizer y = H)
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (η : Measure H) [η.IsHaarMeasure] [η.IsMulRightInvariant]
    (ν : Measure (LeftQuotient H)) (hc : IsCompatible H μ η ν) :
    kpLieDelta F x • kpOrbitOnQuotient H ν x f = kpLieDelta F y • kpOrbitOnQuotient H ν y g := by
  obtain ⟨E, hE, h⟩ := h
  have he : ∀ t, (E t).val = t.val := fun t => hE t
  have hpair : ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer x))]
      [BorelSpace (LeftQuotient (conjugationCentralizer x))]
      [MeasurableSpace (LeftQuotient (conjugationCentralizer y))]
      [BorelSpace (LeftQuotient (conjugationCentralizer y))]
      (a : Measure (conjugationCentralizer x)) [a.IsHaarMeasure] [a.IsMulRightInvariant]
      (b : Measure (conjugationCentralizer y)) [b.IsHaarMeasure] [b.IsMulRightInvariant]
      (α : Measure (LeftQuotient (conjugationCentralizer x)))
      (β : Measure (LeftQuotient (conjugationCentralizer y))),
      MeasurePreserving E a b → IsCompatible _ μ a α → IsCompatible _ μ b β →
      kpLieDelta F x • kpOrbitOnQuotient _ α x f = kpLieDelta F y • kpOrbitOnQuotient _ β y g := by
    intro _ _ _ _ a _ _ b _ _ α β hp ha hb
    have := ha.regular
    have := hb.regular
    have eq := h.apply b a β α hp hb ha (regularOrbitalConvergence (F := F) y hy β)
      (regularOrbitalConvergence (F := F) x hx α)
    rwa [orbit_eq, orbit_eq] at eq
  clear h hE
  generalize conjugationCentralizer x = J, conjugationCentralizer y = K at E he hpair ex ey
  subst J K
  exact hpair η η ν ν (by
    rw [show (E : H → H) = id from funext fun t => Subtype.ext (he t)]
    exact MeasurePreserving.id _) hc hc

/-- In a match via the identity, the two Lie-normalized integrals agree for
every regular right-invariant measure on the common centralizer quotient. -/
theorem KPOrbitalMatchVia.commonQuotient
    (h : KPOrbitalMatchVia (AlgHom.id F R) μ μ g f x y)
    (hx : x ∈ regularSet F R) (hy : y ∈ regularSet F R)
    (H : Subgroup Rˣ) (ex : conjugationCentralizer x = H)
    [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
    (ν : Measure (LeftQuotient H)) [ν.Regular]
    (hi : ∀ t, MeasurePreserving (rightTranslate H t) ν ν) :
    kpLieDelta F x • kpOrbitOnQuotient H ν x f = kpLieDelta F y • kpOrbitOnQuotient H ν y g := by
  subst H
  have ey : conjugationCentralizer y = conjugationCentralizer x := by
    obtain ⟨E, he, _⟩ := h
    have he' : ∀ t, (E t).val = t.val := fun t => he t
    ext t
    constructor
    · intro ht
      obtain ⟨a, ha⟩ := E.surjective ⟨t, ht⟩
      have hh : a.val = t := (he' a).symm.trans (congrArg Subtype.val ha)
      exact hh ▸ a.property
    · intro ht
      have hh : (E ⟨t, ht⟩).val = t := he' _
      exact hh ▸ (E ⟨t, ht⟩).property
  by_cases hn : ν = 0
  · simp [hn, kpOrbitOnQuotient]
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space R := t2Space_of_finiteDimensional F R
  let : LocallyCompactSpace R := locallyCompactSpace_of_finiteDimensional F R
  let : SecondCountableTopology R := secondCountableTopology_of_finiteDimensional F R
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := R)
  let : LocallyCompactSpace Rˣ := hVal.locallyCompactSpace
  let : SecondCountableTopology Rˣ := hVal.isEmbedding.secondCountableTopology
  let : μ.IsMulRightInvariant := unitGroupUnimodularity F R μ
  let J := conjugationCentralizer x
  have hJ : IsClosed (J : Set Rˣ) := isClosed_conjugationCentralizer x
  let : LocallyCompactSpace J := hJ.locallyCompactSpace
  let : SecondCountableTopology J := inferInstanceAs (SecondCountableTopology ↥(J : Set Rˣ))
  let η : Measure J := Measure.haar
  let : η.IsMulRightInvariant := conjugationCentralizerUnimodularity F x η
  obtain ⟨ν₀, hc⟩ := compatibleMeasureExists J hJ μ η
  have := hc.regular
  obtain ⟨c, _, he⟩ := exists_pos_smul_eq_of_rightInvariant_quotient J hJ η ν ν₀ hn
    hc.nonzero hi hc.right_invariant
  have heq := orbit_pair h hx hy J rfl ey η ν₀ hc
  rw [he]
  unfold kpOrbitOnQuotient at heq ⊢
  rw [integral_smul_measure, integral_smul_measure, smul_comm, heq, smul_comm]

end Langlands.KazhdanPatterson
