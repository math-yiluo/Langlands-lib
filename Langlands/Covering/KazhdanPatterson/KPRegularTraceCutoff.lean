import Langlands.Covering.KazhdanPatterson.KPLiftPowerTest
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.HarmonicAnalysis.Distribution.AntiGenuineProjection

/-! # Regular cutoffs for covering distribution characters -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution JacquetLanglands
open Filter _root_.Topology Set
open KTheory GeneralLinear GeneralLinear.Iwasawa
open NormalizedTwoCocycle.Extension (projection projection_inl inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}

private theorem exists_regular_windows (F : Type) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] (r : ℕ) :
    ∃ U : ℕ → Set (GeneralLinear r F),
      (∀ m, IsClopen (U m) ∧ ∀ x ∈ U m, IsRegularSemisimple x) ∧
      ∀ x, IsRegularSemisimple x → ∀ᶠ m in atTop, x ∈ U m := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  let R := {x : GeneralLinear r F | IsRegularSemisimple x}
  have ho : IsOpen R := BaseChange.isOpen_regularSemisimple r
  have : LocallyCompactSpace R := ho.isOpenEmbedding_subtypeVal.locallyCompactSpace
  let K := CompactExhaustion.choice R
  choose U hU hK hR using fun m => SchwartzBruhat.exists_isClopen_between
    ((K.isCompact m).image continuous_subtype_val) ho (fun _ ⟨x, _, he⟩ => he ▸ x.property)
  refine ⟨U, fun m => ⟨hU m, fun _ hx => hR m hx⟩, ?_⟩
  intro x hx
  obtain ⟨m, hm⟩ := K.exists_mem ⟨x, hx⟩
  filter_upwards [eventually_ge_atTop m] with k hk
  exact hK k ⟨⟨x, hx⟩, K.subset hk hm, rfl⟩

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ))

local notation "E" => σ.Extension

/-- Cut off on the preimage of a clopen set of regular semisimple matrices.
The sequence of sets is independent of the test and representation. -/
def kpRegularTraceCutoff (m : ℕ) :
    letI := D.topology
    SchwartzBruhat E →ₗ[ℂ] SchwartzBruhat E :=
  letI := D.topology
  SchwartzBruhat.cutoff (((exists_regular_windows F r).choose_spec.1 m).1.preimage
    D.continuous_projection)

theorem kpRegularTraceCutoff_regular (m : ℕ) :
    letI := D.topology
    ∀ (f : SchwartzBruhat E) (x : E), kpRegularTraceCutoff σ D m f x ≠ 0 →
      IsRegularSemisimple (projection σ x) := by
  let := D.topology
  intro f x hx
  exact ((exists_regular_windows F r).choose_spec.1 m).2 _
    (SchwartzBruhat.mem_of_cutoff_ne_zero _ f hx)

theorem kpRegularTraceCutoff_antiGenuine (m : ℕ) (ε : rootsOfUnity n F →* ℂˣ) :
    letI := D.topology
    ∀ f : SchwartzBruhat E, IsAntiGenuine (inl σ) ε f →
      IsAntiGenuine (inl σ) ε (kpRegularTraceCutoff σ D m f) := by
  let := D.topology
  intro f hf a x
  let U := projection σ ⁻¹' (exists_regular_windows F r).choose m
  have he : inl σ a * x ∈ U ↔ x ∈ U := by
    simp only [U, Set.mem_preimage, map_mul, projection_inl, one_mul]
  change U.indicator f (inl σ a * x) = _ * U.indicator f x
  by_cases hx : x ∈ U
  · rw [Set.indicator_of_mem (he.mpr hx), Set.indicator_of_mem hx, hf a x]
  · rw [Set.indicator_of_notMem (mt he.mp hx), Set.indicator_of_notMem hx, mul_zero]

theorem kpRegularTraceCutoff_tendsto (hn : (n : F) ≠ 0) :
    letI := D.topology
    letI : MeasurableSpace E := borel _
    ∀ (μ : Measure E) [μ.IsHaarMeasure] (T : Distribution E) (Θ : E → ℂ),
    LocallyIntegrable Θ μ → (∀ f : SchwartzBruhat E, T f = ∫ x, f x * Θ x ∂μ) →
    ∀ f, Tendsto (fun m => T (kpRegularTraceCutoff σ D m f)) atTop (𝓝 (T f)) := by
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := D.t2Space
  let : MeasurableSpace E := borel _
  have : BorelSpace E := ⟨rfl⟩
  intro μ _ T Θ hΘ hT f
  have hi (k : SchwartzBruhat E) : Integrable (fun x => k x * Θ x) μ :=
    hΘ.integrable_smul_left_of_hasCompactSupport k.continuous k.hasCompactSupport
  simp only [hT]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x * Θ x‖)
    (fun m => (hi _).aestronglyMeasurable) (hi f).norm
  · intro m
    filter_upwards with x
    simp only [kpRegularTraceCutoff, SchwartzBruhat.cutoff_apply, Set.indicator]
    split <;> simp [mul_nonneg (norm_nonneg _) (norm_nonneg _)]
  · filter_upwards [ae_regularSemisimple_projection σ D hn μ] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [(exists_regular_windows F r).choose_spec.2 _ hx] with m hm
    exact congrArg (· * Θ x) (Set.indicator_of_mem
      (show x ∈ projection σ ⁻¹' (exists_regular_windows F r).choose m from hm) (f : E → ℂ)).symm

section

variable [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) {c : ℤ}
  {hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)}
  {ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

include hH hr hψ in
/-- The cutoffs approximate every irreducible admissible covering character. -/
theorem kpRegularTraceCutoff_character :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ σ.Extension V)
      (ht : IsAdmissible τ), τ.IsIrreducible →
      ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (f : SchwartzBruhat σ.Extension),
      Tendsto (fun m => Character.distribution μ τ ht (kpRegularTraceCutoff σ D m f))
        atTop (𝓝 (Character.distribution μ τ ht f)) := by
  intro κ σ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have : T2Space σ.Extension := D.t2Space
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro V _ _ τ ht hir μ _ f
  obtain ⟨Θ, hΘ, _⟩ := kpCharacterLocalIntegrability F n hζ hn hA H hH r hr c hc ψ hψ D V τ ht hir
  exact kpRegularTraceCutoff_tendsto σ D hn μ _ Θ (hΘ μ).1 (hΘ μ).2 f

end

end Langlands.KazhdanPatterson
