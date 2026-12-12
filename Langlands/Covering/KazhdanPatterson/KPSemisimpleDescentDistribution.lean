import Langlands.Covering.KazhdanPatterson.KPSemisimpleDescentSlice
import Langlands.HarmonicAnalysis.Distribution.HaarTensorFactorization

/-! # Invariant distributions on the lifted semisimple slice -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function MeasureTheory Measure Set _root_.Topology
open BaseChange HarmonicAnalysis
open Hecke.TestFunction (pullback)
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

variable {F A : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CommGroup A]

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F
private local instance : ProperSpace F :=
  ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F

variable {R : Type*} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]
  {σ : CentralTwoCocycle Rˣ A} {D : LocalSplitData (projection σ)} {s : σ.Extension}
  (B : CoverSemisimpleSlice (F := F) σ D s)

local notation "S" => adjointFixedAlgebra (unitConjugationAlgEquiv (F := F) (projection σ s))

namespace CoverSemisimpleSlice

/-- Fixed-unit conjugation restricted to the domain of the lifted slice. -/
def sliceHomeomorph (u : Sˣ) : B.domain ≃ₜ B.domain :=
  (UnitConjugation.conjugationHomeomorph u).subtype fun y => (B.conj_mem_iff u y).symm

theorem sliceHomeomorph_measurePreserving [MeasurableSpace S] [BorelSpace S]
    (ν : Measure S) (u : Sˣ)
    (hν : MeasurePreserving (UnitConjugation.conjugationHomeomorph u) ν ν) :
    MeasurePreserving (B.sliceHomeomorph u) (ν.comap Subtype.val) (ν.comap Subtype.val) := by
  let e := B.sliceHomeomorph u
  let c := UnitConjugation.conjugationHomeomorph u
  let j : B.domain → S := Subtype.val
  have hj := B.isOpen_domain.isOpenEmbedding_subtypeVal.measurableEmbedding
  have hrange : range j = B.domain := Subtype.range_coe
  have hpre : c ⁻¹' B.domain = B.domain := Set.ext fun y => B.conj_mem_iff u y
  refine ⟨e.continuous.measurable, ?_⟩
  change (ν.comap j).map e = ν.comap j
  apply hj.map_injective
  rw [map_map hj.measurable e.continuous.measurable, show j ∘ e = c ∘ j from rfl,
    ← map_map hν.measurable hj.measurable, hj.map_comap, hrange, ← hpre,
    ← restrict_map hν.measurable B.isOpen_domain.measurableSet, hν.map_eq, hpre]

end CoverSemisimpleSlice

/-- The pullback of a conjugation-invariant distribution to the lifted semisimple
slice is the product of cover Haar integration and a distribution invariant under
the kernel of the fixed-unit commutator character. -/
def CoverSemisimpleDescentDistributionStatement [MeasurableSpace S] (ν : Measure S) : Prop :=
  letI := D.topology
  letI := D.isTopologicalGroup
  letI := D.t2Space
  letI : MeasurableSpace σ.Extension := borel _
  letI : BorelSpace σ.Extension := ⟨rfl⟩
  ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (Δ : Distribution σ.Extension) (P : SchwartzBruhat (σ.Extension × B.domain) →ₗ[ℂ]
      SchwartzBruhat σ.Extension),
    SchwartzBruhat.IsTestPushforward (μ.prod (ν.comap Subtype.val)) μ B.conjugation P →
    Distribution.IsConjugationInvariant Δ →
    (∀ u : Sˣ, MeasurePreserving (UnitConjugation.conjugationHomeomorph u) ν ν) →
    ∃ T : Distribution B.domain,
      Δ.comp P = Distribution.tensor (Distribution.ofMeasure μ) T ∧
      ∀ u : (fixedUnitCommutatorCharacter (F := F) σ s).ker,
        Distribution.pushforward (B.sliceHomeomorph u.val) T = T

theorem coverSemisimpleDescentDistribution
    (hcount : @SecondCountableTopology σ.Extension D.topology)
    [LocallyCompactSpace Rˣ] [TotallyDisconnectedSpace Rˣ]
    [SecondCountableTopology S] [MeasurableSpace S] [BorelSpace S]
    (ν : Measure S) [SFinite (ν.comap (Subtype.val : B.domain → S))] :
    CoverSemisimpleDescentDistributionStatement B ν := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let := hcount
  let : MeasurableSpace σ.Extension := borel σ.Extension
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ _ _ Δ P hP hΔ hν
  have : SecondCountableTopology B.domain := IsEmbedding.subtypeVal.secondCountableTopology
  let ρ := ν.comap (Subtype.val : B.domain → S)
  let Q := Δ.comp P
  have hLeft : Distribution.IsLeftInvariantInFirstFactor Q := by
    intro a
    let e := (Homeomorph.mulLeft a).prodCongr (Homeomorph.refl B.domain)
    let E := Distribution.conjugationHomeomorph a
    have he : MeasurePreserving e (μ.prod ρ) (μ.prod ρ) :=
      (measurePreserving_mul_left μ a).prod (MeasurePreserving.id ρ)
    have hE : MeasurePreserving E μ μ :=
      (measurePreserving_mul_right μ _).comp (measurePreserving_mul_left μ a)
    have hconj (z : σ.Extension × B.domain) : B.conjugation (e z) = E (B.conjugation z) := by
      change (a * z.1) * (s * B.lift z.2) * (a * z.1)⁻¹ =
        a * (z.1 * (s * B.lift z.2) * z.1⁻¹) * a⁻¹
      group
    ext f
    change Δ (P (pullback e f)) = Δ (P f)
    rw [hP.pullback (μ.prod ρ) μ e E he hE hconj, ← Distribution.pushforward_apply, hΔ a]
  obtain ⟨T, hT, _⟩ := Distribution.haarTensorFactorization μ Q hLeft
  refine ⟨T, hT, fun u => ?_⟩
  obtain ⟨a, ha⟩ := projection_surjective σ (Units.map (S).val.toMonoidHom u.val)
  let e := (Homeomorph.mulRight a⁻¹).prodCongr (B.sliceHomeomorph u.val)
  apply Distribution.pushforward_eq_of_haarTensor_symmetry μ hT a⁻¹
  have he : MeasurePreserving e (μ.prod ρ) (μ.prod ρ) :=
    (measurePreserving_mul_right μ a⁻¹).prod
      (B.sliceHomeomorph_measurePreserving ν u.val (hν u.val))
  ext f
  change Δ (P (pullback e f)) = Δ (P f)
  rw [hP.pullback (μ.prod ρ) μ e (Homeomorph.refl σ.Extension) he (MeasurePreserving.id μ)
    (B.conjugation_right u.val a ha u.property)]
  congr 1

end Langlands.KazhdanPatterson
