import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrdinary
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePseudoTests
import Langlands.Covering.KazhdanPatterson.KPFixedCentreWeights

/-! # Detecting the covered component by ordinary auxiliary tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis BaseChange JacquetLanglands
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

open scoped Classical

section Ordinary

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ}
    [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
    {I : Type} {W V : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] {G : Type} [Group G]
    {ρ : ∀ i, Representation ℂ G (V i)}
    {π : ∀ i, Representation ℂ (GeneralLinear r F) (W i)}

/-- The weights come from pseudo-coefficients on the ordinary group, and
nonzero entries detect equivalence on the covered group. -/
def HasKPAuxiliaryTraceMatrix (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ G (V i)) (π : ∀ i, Representation ℂ (GeneralLinear r F) (W i))
    (w : I → I → ℂ) : Prop :=
  IsKPPseudoWeight w ∧ (∀ t i, w t i ≠ 0 → Nonempty ((ρ i).Equiv (ρ t))) ∧
  ∃ (χ : Subgroup.center (GeneralLinear r F) →* ℂˣ) (ha : ∀ i, IsAdmissible (π i))
    (f : I → SchwartzBruhat (GeneralLinear r F)), IsKPAuxiliaryPseudoFamily μ π ha χ f ∧
      ∀ t i, w t i = Character.distribution μ (π i) (ha i) (f t)

/-- The fixed-character discrete series condition supplies tests detecting
covered types with the required zero and one weights. -/
theorem IsKPOrdinaryEllipticFamily.exists_traceMatrix [CharZero F] (hr : 0 < r)
    (h : IsKPOrdinaryEllipticFamily ρ π) (μ : Measure (GeneralLinear r F)) [μ.IsHaarMeasure] :
    ∃ w, HasKPAuxiliaryTraceMatrix μ ρ π w := by
  obtain ⟨⟨χ, hc⟩, he⟩ := h
  have ha (i : I) := (hc i).2.1.isAdmissible
  obtain ⟨f, hf⟩ := exists_kpAuxiliaryPseudoFamily μ π ha hr (fun i => (hc i).1)
    (fun i => (hc i).2.1) χ (fun i => (hc i).2.2)
  refine ⟨_, hf.weight, ?_, χ, ha, f, hf, fun _ _ => rfl⟩
  intro t i hti
  apply he
  by_contra hn
  exact hti ((hf.2 t i).trans (ite_eq_right hn))

end Ordinary

namespace KPTraceCoverData


variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r' + 1) c) (v : HeightOneSpectrum (𝓞 K))

local notation "σᵥ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κᵥ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "Hᵥ" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
set_option quotPrecheck false in
local notation "Gᵥ" => GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion

set_option maxHeartbeats 2300000 in
/-- At a finite place use the restriction of the adelic character and the
symbol law of the given cover. The family can include the source lift. -/
theorem exists_auxiliaryTraceMatrix (support : KPGoodRegularSupportStatement)
    (D : LocalSplitData (projection σᵥ))
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    {I : Type} {W V : I → Type} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (σᵥ).Extension (V i)) (π : ∀ i, Representation ℂ Gᵥ (W i))
    (hl : ∀ i, IsKPCharacterLiftWithCentre (kpFinitePlace_natCast_ne_zero v)
      κᵥ Hᵥ c D εᵥ (Ωᵥ Ω) (ρ i) (π i)) (hs : ∀ i, IsEssentiallySquareIntegrable (π i))
    [MeasurableSpace Gᵥ] [BorelSpace Gᵥ] (μ : Measure Gᵥ) [μ.IsHaarMeasure] :
    ∃ w, HasKPAuxiliaryTraceMatrix μ ρ π w := by
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  have h := isKPOrdinaryEllipticFamily_of_lifts (r := r' + 1) (n := n) support
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) Hᵥ (Or.inr rfl) (Nat.succ_pos _) c (C.hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    D εᵥ (Ωᵥ Ω) (fun z => hu ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center
      hζ c C.hc C.ρ C.hJ C.s C.hs v z⟩) ρ π hl hs
  exact h.exists_traceMatrix (Nat.succ_pos _) μ

end KPTraceCoverData

section Comparison


variable {ι : Type} {P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {U : ι → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}
    {W : P → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    {τ : ∀ v, Representation ℂ (G v) (W v)} {hτ : ∀ v, IsAdmissible (τ v)}

/-- A comparison with the product of the two matrices as weights supplies
auxiliary selection at the first place. Here `none` is the source. -/
theorem HasKPAuxiliaryTypeComparison.of_traceMatrices
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r : ℕ}
    [MeasurableSpace (GeneralLinear r F)] [BorelSpace (GeneralLinear r F)]
    {ν : Measure (GeneralLinear r F)} [ν.IsHaarMeasure]
    {Y V : Option ι → Type} [∀ i, AddCommGroup (Y i)] [∀ i, Module ℂ (Y i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)] {H : Type} [Group H]
    {ρ : ∀ i, Representation ℂ H (V i)}
    {σ : ∀ i, Representation ℂ (GeneralLinear r F) (Y i)}
    {a b : Option ι → Option ι → ℂ}
    (ha : HasKPAuxiliaryTraceMatrix ν ρ σ a) (hb : IsKPPseudoWeight b)
    (ht : ∀ t (f : ∀ v, SchwartzBruhat (G v)), HasSum (fun i =>
      (a t (some i) * b t (some i)) * ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v))
      ((a t none * b t none) * ∏ v, Character.distribution (μ v) (τ v) (hτ v) (f v))) :
    HasKPAuxiliaryTypeComparison (fun i => Nonempty ((ρ (some i)).Equiv (ρ none))) μ π hπ τ hτ := by
  refine ⟨Option ι, _, _, none, (ha.1.mul hb).separates, ?_, ht⟩
  intro i hi
  exact ha.2.1 none (some i) (left_ne_zero_of_mul hi)

end Comparison

end Langlands.KazhdanPatterson
