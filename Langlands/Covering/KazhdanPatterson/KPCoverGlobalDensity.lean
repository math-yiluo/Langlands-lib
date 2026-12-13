import Langlands.Covering.KazhdanPatterson.KPCoverLocalDensity
import Langlands.Covering.KazhdanPatterson.KPCharacterSemisimpleGlobalization
import Langlands.Covering.KazhdanPatterson.CoverModularCharacter
import Langlands.HarmonicAnalysis.UnitConjugation.ClopenDensityGluing
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.SchwartzCharacterSymmetry
import Langlands.BaseChange.TwistedCharacter.SemisimpleNormFiber
import Langlands.BaseChange.TwistedCharacter.SemisimpleCommutantTrace

/-! # Globalization of orbital density for finite covers of the general linear group -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Function Set MeasureTheory MeasureTheory.Measure QuotientIntegration TraceFormula _root_.Topology
open BaseChange HarmonicAnalysis HarmonicAnalysis.UnitConjugation Whittaker.BruhatCompatibleSupport
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

section Cutoff

variable {F R E : Type*} [Field F] [Ring R] [Algebra F R] [FiniteDimensional F R]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E]
  {π : E →* Rˣ} {μ : Measure E} {f : SchwartzBruhat E}

/-- Conjugation invariant clopen cutoffs preserve regular orbital vanishing. -/
theorem KPRegularOrbitalVanishing.cutoff (hf : KPRegularOrbitalVanishing F π μ f)
    {V : Set E} (hV : IsClopen V) (hi : ∀ a y : E, a * y * a⁻¹ ∈ V ↔ y ∈ V) :
    KPRegularOrbitalVanishing F π μ (clopenCutoff hV f) := by
  intro y hy C μC _ _ ν hν
  have h (a : E) : a⁻¹ * y * a ∈ V ↔ y ∈ V := by simpa using hi a⁻¹ y
  by_cases hv : y ∈ V
  · have he : twistedOrbitFunction (MonoidHom.id E) y (clopenCutoff hV f : E → ℂ) =
        twistedOrbitFunction (MonoidHom.id E) y (f : E → ℂ) := by
      funext q
      induction q using Quotient.inductionOn with
      | _ a => exact clopenCutoff_apply_of_mem hV f ((h a).mpr hv)
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [he]
    exact hf y hy μC ν hν
  · have he : twistedOrbitFunction (MonoidHom.id E) y (clopenCutoff hV f : E → ℂ) = 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | _ a => exact clopenCutoff_apply_of_notMem hV f ((h a).not.mpr hv)
    unfold orbitalIntegral twistedOrbitalIntegral
    rw [he]
    exact integral_zero _ _

omit [TopologicalSpace E] [IsTopologicalGroup E] [MeasurableSpace E] [BorelSpace E] in
theorem mem_kpSliceSaturation_conj_iff {Y : Type*} (s : E) (ℓ : Y → E) (a y : E) :
    a * y * a⁻¹ ∈ kpSliceSaturation s ℓ ↔ y ∈ kpSliceSaturation s ℓ := by
  have he (k z : E) (hz : z ∈ kpSliceSaturation s ℓ) : k * z * k⁻¹ ∈ kpSliceSaturation s ℓ := by
    obtain ⟨⟨b, x⟩, rfl⟩ := hz
    exact ⟨(k * b, x), groupSliceConjugation_mul _ _ _ _⟩
  exact ⟨fun h => by simpa [mul_assoc] using he a⁻¹ _ h, he a y⟩

end Cutoff

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "Mat" => Matrix (Fin r) (Fin r) F

/-- The lifts of elements of the general linear group with semisimple adjoint action. -/
def kpSemisimpleLifts : Set σ.Extension :=
  {s | Module.End.IsSemisimple (unitConjugationAlgEquiv (F := F) (projection σ s)).toLinearMap}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n] in
theorem kpSemisimpleLifts_lmul {s : σ.Extension} (hs : s ∈ kpSemisimpleLifts σ) :
    (Algebra.lmul F Mat (projection σ s).val).IsSemisimple := by
  exact isSemisimple_mulLeft (X := (projection σ s).val)
    (isSemisimple_toLin'_of_semisimple_adjoint (F := F) (projection σ s) hs)

set_option maxHeartbeats 2500000 in
/-- Orbital vanishing at all lifts of regular elements annihilates every invariant
 distribution on a locally split cover by roots of unity. -/
theorem kpDistribution_eq_zero_of_regularOrbitalVanishing (hr : 0 < r) (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace σ.Extension := borel _
    letI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat σ.Extension),
      KPRegularOrbitalVanishing F (projection σ) μ f →
      ∀ Δ : Distribution σ.Extension, Distribution.IsConjugationInvariant Δ → Δ f = 0 := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have hcount := localSplit_secondCountableTopology σ D
  let : MeasurableSpace σ.Extension := borel _
  let : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ _ f hv Δ hΔ
  have : μ.IsMulRightInvariant :=
    ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one (kpCover_modularCharacter σ D hn) μ
  have : μ.IsInvInvariant := HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  let : NeZero r := ⟨hr.ne'⟩
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : IsModuleTopology F Mat := inferInstanceAs (IsModuleTopology F (Fin r → Fin r → F))
  let : NormedRing Mat := finiteAlgebraNormedRing F Mat
  let : NormedAlgebra F Mat := finiteAlgebraNormedAlgebra F Mat
  let : IsUltrametricDist Mat := finiteAlgebraNormedRing_ultrametric F Mat
  let : ProperSpace Mat := FiniteDimensional.proper F Mat
  obtain ⟨E⟩ := exists_coverExponentialChart σ D hn (fun a => Subtype.ext a.property)
  apply clopenDensityGluing_of_cutoffs (KPRegularOrbitalVanishing F (projection σ) μ) f Δ hv
  intro x _
  obtain ⟨s, hs, hα⟩ := exists_semisimple_mem_cover_conjugacyClosure σ D hn x
  have hg := kpSemisimpleLifts_lmul σ (s := s) hα
  obtain ⟨L⟩ := exists_coverSemisimpleSlice σ D s E hα
  obtain ⟨B⟩ := exists_kpPrincipalWindow σ D s hg hα L.isOpen_domain L.zero_mem
    (fun u y hy => (L.conj_mem_iff u y).mpr hy) L.lift L.continuous_lift L.projects L.lift_zero L.lift_conj
  let V := kpSliceSaturation s B.lift
  have hV : IsClopen V := B.clopen_range
  have hi := mem_kpSliceSaturation_conj_iff s B.lift
  have hsV : s ∈ V := by
    refine ⟨(1, ⟨0, B.zero_mem⟩), ?_⟩
    simp [groupSliceConjugation, kpTranslatedSlice]
    exact B.lift_zero
  obtain ⟨_, hy, a, rfl⟩ := mem_closure_iff.mp hs V hV.isOpen hsV
  refine ⟨V, hV, (hi a x).mp hy, fun g h => ⟨h.cutoff hV hi,
    h.cutoff hV.compl (fun u y => (hi u y).not)⟩, ?_⟩
  exact fun g hsub h => B.localDensity hg hα hcount μ g hsub h Δ hΔ

end Langlands.KazhdanPatterson
