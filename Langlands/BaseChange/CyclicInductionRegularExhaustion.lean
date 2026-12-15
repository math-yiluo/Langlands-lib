import Langlands.BaseChange.GeneralLinearConjugationInduction
import Langlands.BaseChange.KappaTwistedTraceRegularNonvanishingProof
import Langlands.BaseChange.EllipticTraceDetermination
import Langlands.BaseChange.CyclicInductionRestrictionConull
import Langlands.BaseChange.CyclicInductionRegularCutoffMatching
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Regular exhaustion for cyclic induction -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Langlands.JacquetLanglands Langlands.HarmonicAnalysis Filter _root_.Topology
open SigmaLiftCharacterIdentity (coefficients coefficients_conj continuous_coefficients)
open ConcordanceLocalization (cutoff cutoff_apply)

universe u v

private theorem clopen_exhaustion {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [TotallyDisconnectedSpace X] [SecondCountableTopology X]
    {s : Set X} (hs : IsOpen s) :
    ∃ U : ℕ → Set X, (∀ j, IsClopen (U j)) ∧ Monotone U ∧ (⋃ j, U j) = s := by
  let ι := {V : Set X // IsClopen V ∧ V ⊆ s}
  have : Nonempty ι := ⟨⟨∅, isClopen_empty, Set.empty_subset _⟩⟩
  have hc : s ⊆ ⋃ i : ι, i.val := by
    intro x hx
    obtain ⟨V,hV,hxV,hVs⟩ := exists_isClopen_mem_of_isOpen hs hx
    exact Set.mem_iUnion.mpr ⟨⟨V,hV,hVs⟩,hxV⟩
  obtain ⟨a,ha⟩ := (IsLindelof.of_coe (s := s)).indexed_countable_subcover
    (fun i : ι => i.val) (fun i => i.property.1.isOpen) hc
  refine ⟨fun j => ⋃ k ∈ Finset.range (j+1), (a k).val,
    fun _ => isClopen_biUnion_finset fun k _ => (a k).property.1, ?_, ?_⟩
  · intro i j hij
    exact Set.biUnion_subset_biUnion_left (Finset.range_mono (Nat.add_le_add_right hij 1))
  · apply Set.Subset.antisymm
    · exact Set.iUnion_subset fun j => Set.iUnion₂_subset fun k _ => (a k).property.2
    · intro x hx
      obtain ⟨k,hk⟩ := Set.mem_iUnion.mp (ha hx)
      exact Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion₂.mpr ⟨k,Finset.mem_range.mpr (Nat.lt_succ_self k),hk⟩⟩

/-- Conjugation-invariant clopen exhaustion of the regular set. -/
def CyclicInductionRegularExhaustion : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ),
    ∃ U : ℕ → Set (GeneralLinear n F), (∀ j, IsClopen (U j)) ∧ Monotone U ∧
      (⋃ j, U j) = {x | IsRegularSemisimple x} ∧
      ∀ j (x g : GeneralLinear n F), (g⁻¹ * x * g ∈ U j ↔ x ∈ U j)

theorem cyclicInductionRegularExhaustion : CyclicInductionRegularExhaustion.{u} := by
  intro F _ _ _ _ _ n
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.secondCountableTopology F
  have := LocalFieldTopology.totallyDisconnectedSpace F
  obtain ⟨B, hB, hm, he⟩ := clopen_exhaustion (isOpen_separable_polynomialOfCoefficients (F := F) n)
  refine ⟨fun j => coefficients ⁻¹' B j, fun j => (hB j).preimage continuous_coefficients,
    fun _ _ h => Set.preimage_mono (hm h), ?_, ?_⟩
  · rw [← Set.preimage_iUnion, he]
    ext x
    exact (isRegularSemisimple_iff_separable_coefficients x).symm
  · intro j x g
    simp only [Set.mem_preimage, coefficients_conj]

/-- Clopen cutoffs on an increasing exhaustion of a conull locus recover
integration against any locally integrable character. -/
theorem tendsto_integral_clopen_exhaustion {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {Θ : X → ℂ} (hΘ : LocallyIntegrable Θ μ)
    (f : SchwartzBruhat X) {U : ℕ → Set X} (hU : ∀ j, IsClopen (U j)) (hm : Monotone U)
    (ha : ∀ᵐ x ∂μ, ∃ j, x ∈ U j) :
    Tendsto (fun j => ∫ x, cutoff (hU j) f x * Θ x ∂μ) atTop (𝓝 (∫ x, f x * Θ x ∂μ)) := by
  have hi (g : SchwartzBruhat X) : Integrable (fun x => g x * Θ x) μ :=
    hΘ.integrable_smul_left_of_hasCompactSupport g.locallyConstant.continuous g.hasCompactSupport
  refine tendsto_integral_of_dominated_convergence (fun x => ‖f x * Θ x‖)
    (fun j => (hi _).aestronglyMeasurable) (hi f).norm ?_ ?_
  · intro j
    filter_upwards with x
    rw [cutoff_apply]
    split <;> simp only [le_refl, zero_mul, norm_zero, norm_nonneg]
  · filter_upwards [ha] with x hx
    obtain ⟨j,hj⟩ := hx
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j] with i hi
    rw [cutoff_apply, ite_eq_left (hm hi hj)]

/-- The same exhaustion can be used on the inducing group by pullback. -/
theorem ae_mem_restriction_exhaustion {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [IsTopologicalRing E] [IsModuleTopology F E] {d n : ℕ}
    (a : Module.Basis (Fin d) F E) (δ : GeneralLinear n E)
    (hδ : IsRegularSemisimple (restrictionEmbedding a n δ))
    {U : ℕ → Set (GeneralLinear (n * d) F)} (he : (⋃ j, U j) = {x | IsRegularSemisimple x}) :
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure], ∀ᵐ x ∂μ, ∃ j, restrictionEmbedding a n x ∈ U j := by
  let : MeasurableSpace (GeneralLinear n E) := borel _
  have : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro μ hμ
  simp only [← Set.mem_iUnion, he, Set.mem_ofPred_eq]
  exact ae_iff.mpr (cyclicInductionRestrictionConull F E a δ hδ μ hμ)

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  glMeasurableSpace glBorelSpace

universe w w'

set_option maxHeartbeats 1200000 in
/-- For any regular transfers of the cutoffs, the traces on the inducing
side times the lift constant tend to the full twisted trace. -/
theorem tendsto_kappaLift_cutoff_traces {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {E : Type v} [Field E] [Algebra F E]
    [FiniteDimensional F E] [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    {d m : ℕ} {b : Module.Basis (Fin d) F E} {κ : Fˣ →* Circle} {σ : E ≃ₐ[F] E} {e₀ : E}
    {V : Type w} [AddCommGroup V] [Module ℂ V] {W : Type w'} [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ (GeneralLinear m E) W} {hτ : IsAdmissible τ}
    {π : Representation ℂ (GeneralLinear (m * d) F) V} {hπ : IsAdmissible π}
    {A : Module.End ℂ V} {c : ℂ} (hπi : π.IsIrreducible) (hl : IsKappaLift b κ σ e₀ τ hτ π hπ A c)
    {μG : Measure (GeneralLinear (m * d) F)} [μG.IsHaarMeasure]
    {μH : Measure (GeneralLinear m E)} [μH.IsHaarMeasure]
    {U : ℕ → Set (GeneralLinear (m * d) F)} (hU : ∀ j, IsClopen (U j)) (hm : Monotone U)
    (he : (⋃ j, U j) = {x | IsRegularSemisimple x}) (φ : SchwartzBruhat (GeneralLinear (m * d) F))
    (g : ℕ → SchwartzBruhat (GeneralLinear m E))
    (hr : ∀ j x, g j x ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m x))
    (hg : ∀ j, AreKappaMatching b κ σ e₀ μG μH (cutoff (hU j) φ) (g j)) :
    Tendsto (fun j => c * Character.distribution μH τ hτ (g j)) atTop
      (𝓝 (twistedDistribution μG π hπ A φ)) := by
  obtain ⟨Θ,hΘ,_⟩ := kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage
    determinantPreimageCharacterLocalIntegrability F (m*d) κ π hπ hπi A hl.2.1
  obtain ⟨hi,ht⟩ := hΘ μG
  have ha : ∀ᵐ x ∂μG, ∃ j, x ∈ U j := by
    simp only [← Set.mem_iUnion, he, Set.mem_ofPred_eq]
    exact ae_iff.mpr ((regularSemisimpleOpenConull F (m*d)).2 μG)
  rw [ht φ]
  refine (tendsto_integral_clopen_exhaustion hi φ hU hm ha).congr' (Eventually.of_forall fun j => ?_)
  rw [← ht]
  refine hl.2.2 μG μH _ _ ?_ (hr j) (hg j)
  intro x hx
  have hx' : x ∈ Function.support (cutoff (hU j) φ) := hx
  rw [ConcordanceLocalization.support_cutoff] at hx'
  exact (show x ∈ {x | IsRegularSemisimple x} from he ▸ Set.mem_iUnion.mpr ⟨j,hx'.2⟩)

/-- Ordinary traces converge for the pullbacks of the same cutoffs. -/
theorem tendsto_restriction_cutoff_traces {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {E : Type v} [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E] [CharZero E]
    [IsModuleTopology F E] {d m : ℕ} (b : Module.Basis (Fin d) F E) (δ : GeneralLinear m E)
    (hδ : IsRegularSemisimple (restrictionEmbedding b m δ))
    {W : Type w'} [AddCommGroup W] [Module ℂ W]
    (τ : Representation ℂ (GeneralLinear m E) W) (hτ : IsAdmissible τ) (hirr : τ.IsIrreducible)
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    {U : ℕ → Set (GeneralLinear (m * d) F)} (hU : ∀ j, IsClopen (U j)) (hm : Monotone U)
    (he : (⋃ j, U j) = {x | IsRegularSemisimple x}) (f : SchwartzBruhat (GeneralLinear m E))
    (hc : Continuous (restrictionEmbedding b m)) :
    Tendsto (fun j => Character.distribution μH τ hτ (cutoff ((hU j).preimage hc) f)) atTop
      (𝓝 (Character.distribution μH τ hτ f)) := by
  obtain ⟨Θ,hΘ,_⟩ := characterLocalIntegrability E m τ hτ hirr
  obtain ⟨hi,ht⟩ := hΘ μH
  simp only [ht]
  exact tendsto_integral_clopen_exhaustion hi f (fun j => (hU j).preimage hc)
    (fun _ _ h => Set.preimage_mono (hm h)) (ae_mem_restriction_exhaustion b δ hδ he μH)

end Langlands.BaseChange
