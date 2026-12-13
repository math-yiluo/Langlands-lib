import Langlands.BaseChange.CompactCharacterBound.PointwiseDescent
import Langlands.BaseChange.TwistedInducedCharacterFormulaReduction
import Langlands.Representation.Parabolic.LeviInflationAdmissibilityProof
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-! # Character comparison on an open subgroup with finite multiplicity -/

noncomputable section

namespace Langlands.KazhdanPatterson.ProductDetection

open MeasureTheory HarmonicAnalysis JacquetLanglands Character BaseChange _root_.Topology

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- Pullback along a continuous open homomorphism preserves admissibility. -/
theorem admissible_comp_open (i : G →* H) (hc : Continuous i) (ho : IsOpenMap i)
    {π : Representation ℂ H V} (ha : IsAdmissible π) : IsAdmissible (π.comp i) := by
  refine ⟨isSmooth_comp i hc ha.1, fun K => ?_⟩
  rw [fixedVectors_comp_eq_map]
  exact ha.2 ⟨K.toSubgroup.map i, ho _ K.isOpen⟩

variable [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
  [LocallyCompactSpace G] [LocallyCompactSpace H]
  [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]

/-- A local character value restricts to any second countable open subgroup. -/
theorem restrict_value [SecondCountableTopology G] (i : G →* H) (hi : IsOpenEmbedding i)
    (π : Representation ℂ H V) (ha : IsAdmissible π) {x : G} {a : ℂ}
    (h : HasCharacterValue π ha (i x) a) :
    HasCharacterValue (π.comp i) (admissible_comp_open i hi.continuous hi.isOpenMap ha) x a := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.haar
  have hμ : (μ.comap i).IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) _ hi
  rw [← hasTwistedCharacterValue_one_iff]
  apply hasTwistedCharacterValue_of_hasLocalValue
  refine ⟨μ.comap i, hμ, ?_⟩
  rw [twistedDistribution_one]
  have he := CompactCharacterBound.HasLocalValue.comp_openEmbeddingTestExtension hi (h μ)
  have heq : (distribution μ π ha).comp (openEmbeddingTestExtension hi) =
      distribution (μ.comap i) (π.comp i) (admissible_comp_open i hi.continuous hi.isOpenMap ha) :=
    LinearMap.ext fun f => CompactCharacterBound.character_distribution_openEmbeddingTestExtension
      i hi μ π ha _ f
  rwa [heq] at he

variable {ι : Type} [Fintype ι]

/-- An equivalence with a finite family of identical summands. -/
structure Copies (ι : Type) (π : Representation ℂ G V) (ρ : Representation ℂ G W) where
  equiv : V ≃ₗ[ℂ] (ι → W)
  intertwine : ∀ g v i, equiv (π g v) i = ρ g (equiv v i)

/-- Each copy contributes its trace to the character. -/
theorem Copies.distribution_eq [MeasurableSpace G] [BorelSpace G]
    {π : Representation ℂ G V} {ρ : Representation ℂ G W} (e : Copies ι π ρ)
    (ha : IsAdmissible π) (hb : IsAdmissible ρ) (μ : Measure G) [μ.IsHaarMeasure]
    (f : SchwartzBruhat G) :
    distribution μ π ha f = (Fintype.card ι : ℂ) * distribution μ ρ hb f := by
  classical
  let T := finiteRankIntegratedAction μ π ha f
  let p (i : ι) : V →ₗ[ℂ] W := (LinearMap.proj i).comp e.equiv.toLinearMap
  let s (i : ι) : W →ₗ[ℂ] V := e.equiv.symm.toLinearMap.comp (LinearMap.single ℂ (fun _ : ι => W) i)
  let D (i : ι) : finiteRankEnd V :=
    ⟨(s i).comp ((p i).comp T.val), (T.property.comp_left _).comp_left _⟩
  have hsum : T = ∑ i, D i := by
    apply Subtype.ext
    ext v
    rw [Submodule.coe_sum, LinearMap.sum_apply]
    apply e.equiv.injective
    rw [map_sum]
    ext l
    simp [D, p, s, Finset.sum_apply, Pi.single_apply]
  have htrace (i : ι) : FiniteRankEnd.trace (D i) = distribution μ ρ hb f := by
    unfold D
    rw [FiniteRankEnd.trace_comp_of_hasNoetherianRange, distribution_apply]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    ext w
    change p i (Hecke.integratedAction μ π ha.1 f (s i w)) = Hecke.integratedAction μ ρ hb.1 f w
    let P := (p i).intertwiningMap_of_isIntertwiningMap π ρ (fun g v => e.intertwine g v i)
    have hp := Hecke.integratedAction_intertwiner μ ha.1 hb.1 P f (s i w)
    have hi : P (s i w) = w := by
      change p i (s i w) = w
      simp [p, s]
    rw [hi] at hp
    exact hp
    all_goals exact T.property.comp_left _
  change FiniteRankEnd.trace T = _
  rw [hsum, map_sum]
  simp [htrace]

/-- A local value on a sum of copies gives the value divided by the multiplicity
on one copy. -/
theorem Copies.value [Nonempty ι] {π : Representation ℂ G V} {ρ : Representation ℂ G W}
    (e : Copies ι π ρ) (ha : IsAdmissible π) (hb : IsAdmissible ρ) {x : G} {a : ℂ}
    (h : HasCharacterValue π ha x a) :
    HasCharacterValue ρ hb x (a / (Fintype.card ι : ℂ)) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  intro μ _
  obtain ⟨U, hU, hx, ht⟩ := h μ
  refine ⟨U, hU, hx, fun f hf => ?_⟩
  have hm : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hm
  rw [← e.distribution_eq ha hb, ht f hf, ← mul_assoc, mul_div_cancel₀ _ hm]

end Langlands.KazhdanPatterson.ProductDetection
