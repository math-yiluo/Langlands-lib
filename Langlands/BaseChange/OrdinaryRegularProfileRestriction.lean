import Langlands.BaseChange.RegularTransferCharts

/-! # Ordinary normalized regular profiles and restriction to saturated loci -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Set _root_.Topology
open Langlands.JacquetLanglands Langlands.TraceFormula
open Langlands.Topology (HasCompactOpenNeighborhoodBasis hasCompactOpenNeighborhoodBasis_of_mathlib)
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)

universe u v

section Restriction

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {R S : Set G} {θ : G →* G}
variable {B : Type v} [TopologicalSpace B] {p : R → B}

/-- Restrict the centralizer and quotient families to a smaller locus. -/
def RegularOrbitalMeasures.restrict (M : RegularOrbitalMeasures θ μ R) (hS : S ⊆ R) :
    RegularOrbitalMeasures θ μ S where
  centralizer s := M.centralizer (inclusion hS s)
  quotient s := M.quotient (inclusion hS s)
  haar s := M.haar (inclusion hS s)
  rightInvariant s := M.rightInvariant (inclusion hS s)
  compatible s := M.compatible (inclusion hS s)

theorem RegularOrbitalMeasures.IsNormalized.restrict {M : RegularOrbitalMeasures θ μ R}
    (hM : M.IsNormalized) (hS : S ⊆ R) : (M.restrict hS).IsNormalized :=
  fun s => hM (inclusion hS s)

/-- The profile data restrict to an open subset saturated for the parameter map. -/
theorem RegularOrbitalProfileData.restrict {M : RegularOrbitalMeasures θ μ R}
    (D : RegularOrbitalProfileData M p) (hS : S ⊆ R) (hSo : IsOpen S)
    (hsat : ∀ r s : R, p r = p s → r.val ∈ S → s.val ∈ S) :
    RegularOrbitalProfileData (M.restrict hS) (p ∘ inclusion hS) := by
  have hi : IsOpenEmbedding (inclusion hS) :=
    IsOpenEmbedding.inclusion hS (hSo.preimage continuous_subtype_val)
  refine ⟨hSo, D.continuous.comp hi.continuous, D.isOpenMap.comp hi.isOpenMap, ?_, ?_, ?_, ?_⟩
  · intro s g
    obtain ⟨r, hr, hp⟩ := D.orbit (inclusion hS s) g
    exact ⟨⟨r.val, hsat (inclusion hS s) r hp.symm s.property⟩, hr, hp⟩
  · intro s f hf
    exact D.integrable (inclusion hS s) f (hf.trans hS)
  · intro f hf
    exact (D.locallyConstant f (hf.trans hS)).comp_continuous hi.continuous
  · intro f hf r s hp
    exact D.invariant f (hf.trans hS) (inclusion hS r) (inclusion hS s) hp

end Restriction

/-- Ordinary regular coefficient charts give profiles for normalized centralizer measures. -/
theorem exists_normalizedOrdinaryProfiles (K : Type u) [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ)
    [MeasurableSpace (GeneralLinear n K)] [BorelSpace (GeneralLinear n K)]
    (μ : Measure (GeneralLinear n K)) [μ.IsHaarMeasure] :
    ∃ M : RegularOrbitalMeasures (MonoidHom.id _) μ {r | IsRegularSemisimple r},
      M.IsNormalized ∧ RegularOrbitalProfileData M (fun r => coefficients r.val) := by
  let : T2Space K := LocalFieldTopology.t2Space K
  let : SecondCountableTopology K := LocalFieldTopology.secondCountableTopology K
  let : TotallyDisconnectedSpace K := LocalFieldTopology.totallyDisconnectedSpace K
  let : T2Space (GeneralLinear n K) := LocalFieldTopology.generalLinear_t2Space K n
  let : LocallyCompactSpace (GeneralLinear n K) := LocalFieldTopology.generalLinear_locallyCompactSpace K n
  let : SecondCountableTopology (GeneralLinear n K) := LocalFieldTopology.generalLinear_secondCountableTopology K n
  let : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  let : μ.IsMulRightInvariant := generalLinear_haar_rightInvariant K n μ
  let R : Set (GeneralLinear n K) := {r | IsRegularSemisimple r}
  obtain ⟨M, hM⟩ := RegularOrbitalMeasures.exists_isNormalized (θ := MonoidHom.id _)
    (μ := μ) (R := R) continuous_id
    (fun r => regularCentralizer_hasLargestCompactOpenSubgroup K n r.val r.property)
    (fun r => glCentralizer_mul_comm r.property)
  have horbit (r : R) (g : GeneralLinear n K) :
      ∃ s : R, s.val = twistedConj (MonoidHom.id _) g r.val ∧ coefficients s.val = coefficients r.val := by
    have hs : IsRegularSemisimple (g⁻¹ * r.val * g) :=
      (isRegularSemisimple_conj_iff _ _).mpr r.property
    exact ⟨⟨g⁻¹ * r.val * g, hs⟩, rfl, coefficients_conj g r.val⟩
  exact ⟨M, hM, regularOrbitalProfilesFromCharts (MonoidHom.id _) continuous_id μ R
    (isOpen_regularSemisimple n) (fun r => coefficients r.val)
    (continuous_coefficients.comp continuous_subtype_val)
    hasCompactOpenNeighborhoodBasis_of_mathlib horbit
    exists_ordinaryRegularOrbitalChart M hM⟩

end Langlands.BaseChange
