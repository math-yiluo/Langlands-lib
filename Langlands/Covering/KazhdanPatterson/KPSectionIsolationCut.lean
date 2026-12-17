import Langlands.Covering.KazhdanPatterson.KPSectionFiniteCut
import Langlands.TraceFormula.GeneralLinearCompactClassFiniteness
import Langlands.BaseChange.RegularOrbitParameters

/-! # Isolating a rational regular class by one finite factor -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.KazhdanPatterson
open Global TraceFormula BaseChange JacquetLanglands IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity NumberField
open SigmaLiftCharacterIdentity (coefficients coefficients_conj coefficients_baseChange
  continuous_coefficients)
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "E" v:arg => AbsoluteValue.Completion (HeightOneSpectrum.adicAbv K v)

/-- The cut contains the target and excludes every other rational class meeting `Ω`. -/
def IsKPSectionIsolationCut (Ω : Set (AdelicGL K r)) (t : RationalGL K r)
    (v : Global.FinitePlace K) (S : KPSectionCut (GeneralLinear r (E v))) : Prop :=
  baseChange K (E v) r t ∈ S.carrier ∧ ∀ y : RationalGL K r,
    (∃ g : AdelicGL K r, g⁻¹ * AdelicGL.rational K r y * g ∈ Ω) →
    baseChange K (E v) r y ∈ S.carrier → IsConj y t

/-- Separate characteristic coefficients in the completion and descend equality
of coefficients to the number field. -/
theorem exists_kpSectionIsolationCut {Ω : Set (AdelicGL K r)} (hΩ : IsCompact Ω)
    {t : RationalGL K r} (ht : IsRegularSemisimple t) (v : Global.FinitePlace K) :
    ∃ S, IsKPSectionIsolationCut Ω t v S := by
  have := LocalFieldTopology.t2Space (E v)
  have := LocalFieldTopology.totallyDisconnectedSpace (E v)
  obtain ⟨R,hR⟩ := generalLinearCompactClassFiniteness K r Ω hΩ
  let B := baseChange K (E v) r
  let A := (coefficients ∘ B) '' (↑R : Set (RationalGL K r)) \ {coefficients (B t)}
  have hA : A.Finite := ((R.finite_toSet).image _).sdiff
  have htA : coefficients (B t) ∈ Aᶜ := fun h => h.2 rfl
  obtain ⟨U, hU, htU, hsub⟩ := exists_isClopen_mem_of_isOpen hA.isClosed.isOpen_compl htA
  refine ⟨⟨coefficients ⁻¹' U, hU.preimage continuous_coefficients, fun x g => ?_⟩,
    htU, fun y hy hyU => ?_⟩
  · simp only [Set.mem_preimage, coefficients_conj]
  change coefficients (B y) ∈ U at hyU
  obtain ⟨z, hz, a, rfl⟩ := hR y hy
  have hm : coefficients (B y) ∈ (coefficients ∘ B) '' (↑R : Set (RationalGL K r)) :=
    ⟨_, hz, by simp only [Function.comp_apply, map_mul, map_inv, coefficients_conj]⟩
  have he : coefficients (B t) = coefficients (B y) :=
    (by_contra fun h => hsub hyU ⟨hm, h⟩ : coefficients (B y) = coefficients (B t)).symm
  have he' : coefficients t = coefficients y := by
    funext i
    apply (algebraMap K (E v)).injective
    simpa only [B, coefficients_baseChange] using congrFun he i
  obtain ⟨g, hg⟩ := exists_conj_of_regular_coefficients_eq ht he'
  exact isConj_iff.mpr ⟨g, by rw [← hg]; group⟩

end Langlands.KazhdanPatterson
