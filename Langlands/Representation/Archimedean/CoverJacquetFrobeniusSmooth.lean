import Langlands.Representation.Archimedean.CoverJacquetFrobeniusExtension
import Langlands.Representation.Archimedean.CoverInducedSectionTranslatedEvaluation
import Langlands.Representation.Archimedean.CoverMinimalInducedLieAction

/-!
# Smooth extension of the covered Frobenius adjoint

Translated Hilbert evaluation gives a continuous intertwiner into smooth
sections for a parabolic pair with zero split part.
-/

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient

open Function MeasureTheory Langlands.Archimedean
open scoped _root_.Topology

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {p : E →* G} {hp : IsFiniteCentralCover p}
  {π : IrreducibleUnitaryHilbertRepresentation E (R.coverMaximalCompact p)}
  {P : ParabolicPair R} (d : CoverJacquetEigenquotient R p hp π P)
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (ν : Measure (R.coverMaximalCompact p)) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (μ : Measure E) [μ.IsHaarMeasure] (hP : IsMinimalParabolicPair P) (hR : R.IsInnerType)

local notation "K" => R.coverMaximalCompact p
local notation "τ" => d.inducing.action
local notation "η" => P.hermitianDualExponent d.normalizedExponent
local notation "S" => P.inducedSmooth p τ η
local notation "e" => minimalCoverInducedCompactRestrictionEquiv p P hp τ hP η

/-- The Hilbert extension evaluated on the compact restriction at the Hermitian-dual exponent. -/
def frobeniusSectionEvaluation : S →ₗ[ℂ] π.Space :=
  (d.frobeniusHilbertLift ν μ hP hR).toLinearMap.comp (LinearEquiv.toLinearMap e)

local notation "L" => d.frobeniusSectionEvaluation ν μ hP hR

/-- The Hilbert evaluation is continuous on normalized sections. -/
theorem continuous_frobeniusSectionEvaluation :
    Continuous[coverInducedSectionTopology p P τ η, inferInstance] L := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  let : TopologicalSpace ↥(P.inducedSmooth p τ 0) := coverInducedSectionTopology p P τ 0
  let : TopologicalSpace ↥S := coverInducedSectionTopology p P τ η
  change Continuous L
  exact (d.frobeniusHilbertLift ν μ hP hR).continuous.comp
    ((coverInducedCompactRestrictionHomeomorph p P hp τ).continuous.comp
      (continuous_twistInducedSection p P τ hp hP η 0))

/-- Translated evaluation is the group action on the Hilbert image. -/
theorem frobeniusSectionEvaluation_translate (F : S) (a : E) :
    L (P.inducedSectionLeftTranslate p τ η a F) = π.action a (L F) := by
  apply d.frobeniusHilbertLift_translate ν μ hP hR F a (e F)
    (e (P.inducedSectionLeftTranslate p τ η a F))
  · funext k
    exact (minimalCoverInducedCompactRestrictionEquiv_apply p P hp τ hP η F k).symm
  · funext k
    exact (minimalCoverInducedCompactRestrictionEquiv_apply p P hp τ hP η
      (P.inducedSectionLeftTranslate p τ η a F) k).symm

/-- Every compact-finite vector lies in the Hilbert image of normalized sections. -/
theorem exists_frobeniusSectionEvaluation_eq_compactFinite
    (v : R.coverCompactFinitePart p hp π) :
    ∃ F : S, L F = R.coverCompactFiniteInclusion p hp π v := by
  obtain ⟨w, hw⟩ := d.frobeniusAdjoint_surjective ν μ hP v
  refine ⟨(LinearEquiv.symm e) w.val, ?_⟩
  change d.frobeniusHilbertLift ν μ hP hR (e ((LinearEquiv.symm e) w.val)) = _
  rw [LinearEquiv.apply_symm_apply, d.frobeniusHilbertLift_compactFinite ν μ hP hR, hw]

variable {D : ParabolicPair R} (hD : D.splitPart = ⊥)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
include hp hD in
private theorem coverN_eq_bot_of_splitPart_eq_bot :
    D.coverN p = ⊥ := by
  have hnil : D.nilradical = ⊥ := by
    refine le_antisymm (iSup_le fun α => iSup_le fun ha => ?_) bot_le
    have hα := ha.2
    rw [show D.regularElement = 0 from Subtype.ext ((Submodule.mem_bot ℝ).mp
      (hD ▸ D.regularElement.property)), map_zero] at hα
    exact (lt_irrefl 0 hα).elim
  refine le_antisymm ((Subgroup.closure_le _).mpr ?_) bot_le
  rintro _ ⟨Y, hY, rfl⟩
  rw [hnil, Submodule.mem_bot] at hY
  rw [show Y = 0 from Subtype.ext hY, R.coverOneParameter_apply p hp, smul_zero, R.coverExp_zero p hp]
  exact Subgroup.one_mem _

local notation "σD" => MonoidHom.comp π.action (Subgroup.subtype (D.coverM p))

include hD in
private theorem frobeniusTranslatedEvaluation_mem (F : S) :
    coverTranslatedSectionEvaluation p P τ L F ∈ D.inducedSmooth p σD 0 := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  obtain ⟨I, C, _, hb⟩ := exists_coverInducedSectionFiniteBound p P τ L
    (d.continuous_frobeniusSectionEvaluation ν μ hP hR)
  refine ⟨(coverTranslatedSectionEvaluation_smooth_bound p P τ hp L I hb F).1, ?_⟩
  intro g m X n
  have hX : X = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp (hD ▸ X.property))
  have hn : (n : E) = 1 :=
    Subgroup.mem_bot.mp (coverN_eq_bot_of_splitPart_eq_bot (p := p) (hp := hp) hD ▸ n.property)
  change L (P.inducedSectionLeftTranslate p τ η (g * (m : E) * D.coverA p X * (n : E))⁻¹ F) =
    Complex.exp (-((0 : D.ComplexDual) X + (D.rho X : ℂ))) •
      π.action ((m : E)⁻¹) (L (P.inducedSectionLeftTranslate p τ η g⁻¹ F))
  simp only [hX, hn, D.coverA_zero p hp, mul_one, map_zero, Complex.ofReal_zero,
    add_zero, neg_zero, Complex.exp_zero, one_smul, mul_inv_rev,
    d.frobeniusSectionEvaluation_translate ν μ hP hR]
  rw [map_mul]
  rfl

/-- The smooth Frobenius lift into normalized sections for a zero-split pair. -/
def frobeniusSmoothLift : S →ₗ[ℂ] D.inducedSmooth p σD 0 :=
  (coverTranslatedSectionEvaluation p P τ L).codRestrict _
    (d.frobeniusTranslatedEvaluation_mem ν μ hP hR hD)

local notation "A" => d.frobeniusSmoothLift ν μ hP hR hD

/-- The smooth lift is the inverse orbit of the Hilbert evaluation. -/
theorem frobeniusSmoothLift_apply (F : S) (g : E) : (A F).val g = π.action g⁻¹ (L F) :=
  d.frobeniusSectionEvaluation_translate ν μ hP hR F g⁻¹

/-- The Frobenius lift is continuous for the smooth section topologies. -/
theorem continuous_frobeniusSmoothLift :
    Continuous[coverInducedSectionTopology p P τ η, coverInducedSectionTopology p D σD 0] A := by
  let : CompactSpace ↥K := isCompact_iff_compactSpace.mp (R.isCompact_coverMaximalCompact p hp)
  obtain ⟨I, C, _, hb⟩ := exists_coverInducedSectionFiniteBound p P τ L
    (d.continuous_frobeniusSectionEvaluation ν μ hP hR)
  exact continuous_coverTranslatedSectionMap p P τ hp L I hb σD 0 A (fun _ => rfl)

/-- The smooth lift intertwines the left translations on the section spaces. -/
theorem frobeniusSmoothLift_translate (F : S) (a : E) :
    A (P.inducedSectionLeftTranslate p τ η a F) =
      D.inducedSectionLeftTranslate p σD 0 a (A F) := by
  apply Subtype.ext
  funext g
  change (A (P.inducedSectionLeftTranslate p τ η a F)).val g = (A F).val (a⁻¹ * g)
  rw [d.frobeniusSmoothLift_apply ν μ hP hR hD, d.frobeniusSmoothLift_apply ν μ hP hR hD,
    d.frobeniusSectionEvaluation_translate ν μ hP hR, mul_inv_rev, inv_inv, map_mul]
  rfl

end Langlands.RealReductive.RealReductiveGroup.CoverJacquetEigenquotient
