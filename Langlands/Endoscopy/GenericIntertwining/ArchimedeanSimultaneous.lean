import Langlands.Endoscopy.GenericIntertwining.ArchimedeanChamber
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGallery
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWeylConvergence

/-! # A common region of absolute convergence for successive Weyl integrals -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive Langlands.Archimedean Langlands.Analysis.Meromorphic
open MeasureTheory Filter Set
open scoped _root_.Topology Manifold

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup}

namespace WeylLift

variable (w : WeylLift P Q)

/-- A translated cone with inequalities only for the roots reversed by the lift. -/
def inversionCone (c : ℝ) : Set P.ComplexDual :=
  {ν | ∀ α ∈ w.inversions, ∀ H, P.IsTraceDual α H → c < (ν H).re}

theorem isOpen_inversionCone (c : ℝ) : IsOpen (w.inversionCone c) := by
  apply isOpen_iff_mem_nhds.mpr
  intro ν hν
  change ∀ᶠ η : P.ComplexDual in 𝓝 ν, ∀ α ∈ w.inversions,
    ∀ H, P.IsTraceDual α H → c < (η H).re
  apply (eventually_all_finite w.inversions_finite).mpr
  intro α hα
  obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
  have h : ContinuousAt (fun η : P.ComplexDual => (η H).re) ν :=
    (Complex.continuous_re.comp (P.continuous_complexDual_eval H)).continuousAt
  filter_upwards [h.eventually (lt_mem_nhds (hν α hα H hH))] with η hη H' hH'
  rw [hH'.unique hH]
  exact hη

theorem mem_inversionCone {c c' : ℝ} (hc : c ≤ c') {ν : P.ComplexDual}
    (hν : ν ∈ P.positiveConeTranslate c') : ν ∈ w.inversionCone c :=
  fun α hα H hH => lt_of_le_of_lt hc (hν α hα.1 H hH)

theorem parameter_mem_inversionCone (b : WeylLift Q S) (h : w.NoCancellation b)
    {c c' : ℝ} (hc : c ≤ c') {ν : P.ComplexDual} (hν : ν ∈ P.positiveConeTranslate c') :
    w.parameter ν ∈ b.inversionCone c :=
  fun _ hβ _ hH => lt_of_le_of_lt hc (w.parameter_gt_of_noCancellation b h hν hβ hH)

variable [MeasurableSpace w.domain] [BorelSpace w.domain] {μ : Measure w.domain}

/-- The integral on the set of absolute scalar convergence, extended by zero
solely to give a family indexed by the whole parameter space. -/
def initialOperator (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ)
    (ν : P.ComplexDual) : w.Operator σ ν := by
  classical
  exact if h : Integrable (w.weight ν) μ then w.integralOperator hσ h hμ else 0

theorem realizes_initialOperator (hσ : σ.IsUnitary) (hμ : w.MeasureLaw μ)
    {ν : P.ComplexDual} (hν : Integrable (w.weight ν) μ) :
    w.Realizes μ (w.initialOperator hσ hμ ν) := by
  rw [initialOperator, dite_eq_left hν]
  exact w.realizes_integralOperator hσ hν hμ

/-- A sufficient convergence estimate that ignores every root outside the
inversion set. The constant depends only on the lift and measure. -/
theorem exists_integrable_inversionCone [IsFiniteMeasureOnCompacts μ]
    (hμ : w.MeasureLaw μ) (hw : w.HasOppositeRepresentatives) :
    ∃ c : ℝ, w.inversionCone c ⊆ interior {ν | Integrable (w.weight ν) μ} := by
  obtain ⟨A, -, hA⟩ := w.exists_integrable_weight_of_contracted hμ hw
  let ξ := (A - 1) • P.rho
  obtain ⟨D, hD⟩ := P.exists_isTraceDual_of_linearForm ξ
  obtain ⟨c, hc⟩ := (w.inversions_finite.image (fun α => α D)).bddAbove
  refine ⟨c, interior_maximal ?_ (w.isOpen_inversionCone c)⟩
  intro ν hν
  obtain ⟨N, hN⟩ := P.exists_isTraceDual_of_linearForm (P.shiftedExponent A ν)
  refine hA ν N hN (w.contracts_of_inversions N ?_)
  intro α hα
  obtain ⟨H, hH⟩ := P.exists_isTraceDual_of_linearForm α
  rw [← hH N, traceForm_comm, hN H]
  change 0 < (ν H).re - ξ H
  rw [← hD H, traceForm_comm, hH D]
  exact sub_pos.mpr (lt_of_le_of_lt (hc (mem_image_of_mem _ hα)) (hν α hα H hH))

end WeylLift

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S}
  [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
  [BorelSpace a.domain] [BorelSpace b.domain] [BorelSpace w.domain]
  {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}
  [IsFiniteMeasureOnCompacts μ] [IsFiniteMeasureOnCompacts η] [IsFiniteMeasureOnCompacts ξ]
  (hμ : a.MeasureLaw μ) (hη : b.MeasureLaw η) (hξ : w.MeasureLaw ξ)
  (ha : a.HasOppositeRepresentatives) (hb : b.HasOppositeRepresentatives)
  (hw : w.HasOppositeRepresentatives) (hn : a.NoCancellation b)

include hμ hη hξ ha hb hw hn

/-- The three scalar convergence interiors overlap after transport of the
middle parameter. Every sufficiently deep source chamber lies in the overlap. -/
theorem exists_common_convergence :
    ∃ U : Set P.ComplexDual, IsOpen U ∧ U.Nonempty ∧
      (∃ c, P.positiveConeTranslate c ⊆ U) ∧
      ∀ ν ∈ U, ν ∈ interior {x | Integrable (a.weight x) μ} ∧
        a.parameter ν ∈ interior {y | Integrable (b.weight y) η} ∧
        ν ∈ interior {x | Integrable (w.weight x) ξ} := by
  obtain ⟨r, hr⟩ := a.exists_integrable_inversionCone hμ ha
  obtain ⟨s, hs⟩ := b.exists_integrable_inversionCone hη hb
  obtain ⟨t, ht⟩ := w.exists_integrable_inversionCone hξ hw
  let U := a.inversionCone r ∩ (a.parameter ⁻¹' b.inversionCone s ∩ w.inversionCone t)
  have ho : IsOpen U := (a.isOpen_inversionCone r).inter
    (((b.isOpen_inversionCone s).preimage a.parameterEquiv.continuous).inter
      (w.isOpen_inversionCone t))
  have hsub : P.positiveConeTranslate (max r (max s t)) ⊆ U := fun _ h =>
    ⟨a.mem_inversionCone (le_max_left _ _) h,
      a.parameter_mem_inversionCone b hn ((le_max_left _ _).trans (le_max_right _ _)) h,
      w.mem_inversionCone ((le_max_right _ _).trans (le_max_right _ _)) h⟩
  obtain ⟨_, h⟩ := (P.eventually_mem_positiveConeTranslate (max r (max s t))).exists
  exact ⟨U, ho, ⟨_, hsub h⟩, ⟨_, hsub⟩, fun _ hν => ⟨hr hν.1, hs hν.2.1, ht hν.2.2⟩⟩

namespace Product

variable (p : Product a b w) [SFinite μ] [SFinite η]
  (hc : MeasurePreserving p.chart (μ.prod η) ξ)

include hc

/-- On a nonempty open set the actual absolute integrals multiply on every
smooth section, with the zero-Levi correction of the chosen representatives. -/
theorem initial_eq_join (hσ : σ.IsUnitary) :
    ∃ U : Set P.ComplexDual, IsOpen U ∧ U.Nonempty ∧ ∀ ν ∈ U,
      a.Realizes μ (a.initialOperator hσ hμ ν) ∧
      b.Realizes η (b.initialOperator (σ := a.act σ) (fun m => hσ (a.levi m)) hη
        (a.parameter ν)) ∧
      w.Realizes ξ (w.initialOperator hσ hξ ν) ∧
      w.initialOperator hσ hξ ν = p.join (a.initialOperator hσ hμ ν)
        (b.initialOperator (σ := a.act σ) (fun m => hσ (a.levi m)) hη (a.parameter ν)) := by
  obtain ⟨U, ho, hne, -, hU⟩ := exists_common_convergence hμ hη hξ ha hb hw hn
  refine ⟨U, ho, hne, fun ν hν => ?_⟩
  obtain ⟨h₁, h₂, h₃⟩ := hU ν hν
  have i₁ := interior_subset h₁
  have i₂ := interior_subset h₂
  have i₃ := interior_subset h₃
  have hA := a.realizes_initialOperator hσ hμ (ν := ν) i₁
  have hB := b.realizes_initialOperator (σ := a.act σ) (fun m => hσ (a.levi m)) hη
    (ν := a.parameter ν) i₂
  have hJ := w.realizes_initialOperator hσ hξ (ν := ν) i₃
  exact ⟨hA, hB, hJ, p.eq_align_comp hc hA hB hJ⟩

/-- Meromorphic continuation of the unnormalized product from agreement of
each family with its own integral on the interior of absolute convergence. -/
theorem eq_join_of_continuation
    {x : P.ComplexDual} {y : Q.ComplexDual} {U V D : Set P.ComplexDual}
    {A : ∀ ν, a.Operator σ ν} {B : ∀ ν, b.Operator (a.act σ) (a.parameter ν)}
    {J : ∀ ν, w.Operator σ ν}
    (had : Langlands.Archimedean.IsAdmissible (a.act σ).action Q.zeroLevi.maximalCompact)
    (hbd : Langlands.Archimedean.IsAdmissible (b.act (a.act σ)).action S.zeroLevi.maximalCompact)
    (hA : Tested x y A (fun f => IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) f U))
    (hB : Tested y (b.parameter (a.parameter x)) B
      (fun f => IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) f V))
    (hJ : Tested x (w.parameter x) J (fun f => IsMeromorphicOn 𝓘(ℂ, P.ComplexDual) f D))
    (iA : ∀ ν ∈ U, ν ∈ interior {z | Integrable (a.weight z) μ} → a.Realizes μ (A ν))
    (iB : ∀ ν ∈ V, a.parameter ν ∈ interior {z | Integrable (b.weight z) η} → b.Realizes η (B ν))
    (iJ : ∀ ν ∈ D, ν ∈ interior {z | Integrable (w.weight z) ξ} → w.Realizes ξ (J ν)) :
    ∀ ν ∈ D ∩ (U ∩ V), ∀ F ∈ kFiniteVectors (Ind P σ x) R.maximalCompact,
      inPicture x (w.parameter x) (J ν) F =
        inPicture x (w.parameter x) (p.join (A ν) (B ν)) F := by
  obtain ⟨W, ho, hne, -, hW⟩ := exists_common_convergence hμ hη hξ ha hb hw hn
  apply p.eq_join_of_integrals (r := id) had hbd hA hB hJ hc ho hne
  rintro ν ⟨hν, hd, hu, hv⟩
  obtain ⟨h₁, h₂, h₃⟩ := hW ν hν
  exact ⟨iA ν hu h₁, iB ν hv h₂, iJ ν hd h₃⟩

end Product
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
