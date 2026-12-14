import Langlands.Covering.KazhdanPatterson.KPTraceIsotypicProducts
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftOfTrace

/-! # Outside character lifts from insertion of a matching pair -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory Global NumberField IsDedekindDomain KTheory JacquetLanglands HarmonicAnalysis
open GlobalClassFieldTheory.Reciprocity
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open scoped NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {J : Type}

/-- Inserting a local pair multiplies the linear trace by `x` and each covering
term by `y j`. The covering values coincide on the support of the original sum. -/
def kpTraceInsertion (a : ℂ) (b : J → ℂ) (x : ℂ) (y : J → ℂ) : Prop :=
  HasSum (fun j => b j * y j) (a * x) ∧
  ∀ j k, b j ≠ 0 → b k ≠ 0 → y j = y k

theorem kpTraceInsertion.eq {a x : ℂ} {b y : J → ℂ} (h : kpTraceInsertion a b x y)
    (ha : a ≠ 0) (hs : HasSum b a) {j : J} (hj : b j ≠ 0) : y j = x := by
  have he : HasSum (fun k => b k * y k) (a * y j) := by
    refine (hs.mul_right (y j)).congr_fun ?_
    intro k
    by_cases hk : b k = 0
    · rw [hk, zero_mul, zero_mul]
    rw [h.2 k j hk hj]
  exact mul_left_cancel₀ ha (he.unique h.1)

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)
  (v : HeightOneSpectrum (𝓞 K))

set_option quotPrecheck false
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r + 1) Fv
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "ιv" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

set_option maxHeartbeats 2600000 in
/-- At each finite place, choose the remaining two Haar measures independently of
the family. A nonzero comparison with regular insertions gives actual local lifts
at every index of nonzero weight. -/
theorem localLift_of_insertions (D : LocalSplitData (projection σ)) :
    letI := C.topology
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.t2Space Fv
    letI := LocalFieldTopology.generalLinear_t2Space Fv (r + 1)
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r + 1)
    letI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r + 1)
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    letI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace (σ).Extension := borel _
    letI : BorelSpace (σ).Extension := ⟨rfl⟩
    letI : MeasurableSpace Fvˣ := borel _
    letI : BorelSpace Fvˣ := ⟨rfl⟩
    ∀ (μZ : Measure Fvˣ) [μZ.IsHaarMeasure] (μt : Measure (σ).Extension) [μt.IsHaarMeasure],
    ∃ (μ : Measure G) (μZt : Measure (Subgroup.center (σ).Extension))
      (_ : μ.IsHaarMeasure), μZt.IsHaarMeasure ∧
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant _ _ ν), IsFiniteMeasure ν →
    ∀ (X : J → Submodule ℂ (Lp ℂ 2 ν)),
    (∀ j, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val (X j)) →
    ∀ (ω : Fvˣ →* ℂˣ), IsOpen (ω.ker : Set Fvˣ) →
    ∀ {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W)
      (hπ : IsAdmissible π), π.IsIrreducible →
    ∀ {a : ℂ} {b : J → ℂ}, a ≠ 0 → HasSum b a →
    (∀ (f : SchwartzBruhat G) (ft : SchwartzBruhat (σ).Extension),
      (∀ y, ft y ≠ 0 → y ∈ determinantPowerPreimage σ n ∧ IsRegularSemisimple (projection σ y)) →
      AreKPCentralAverageMatching (kpFinitePlace_natCast_ne_zero v) κ H c ε μZ μZt ω f ft →
      kpTraceInsertion a b
        (((LocalField.residueNormalizedAbsoluteValue Fv (n : Fv) : ℂ) ^ (r + 1) *
          ((kpCharacterLiftConstant Fv (r + 1) n c)⁻¹ : ℂ)) * Character.distribution μ π hπ f)
        (fun j => kpIsotypicCharacter μt hν ιv (X j) ft)) →
    ∀ j, b j ≠ 0 → ∃ (Wt : Type) (_ : AddCommGroup Wt) (_ : Module ℂ Wt)
      (πt : Representation ℂ (σ).Extension Wt),
      IsKPL2RightTranslationIsotypic ν hν πt ιv (X j) ∧
      IsKPFinitePlaceLocalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property πt π := by
  let := C.topology
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space Fv
  have := LocalFieldTopology.generalLinear_t2Space Fv (r + 1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace Fv (r + 1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace Fv (r + 1)
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  let : MeasurableSpace Fvˣ := borel _
  have : BorelSpace Fvˣ := ⟨rfl⟩
  have : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K Fv).injective
  intro μZ _ μt _
  have hd (t u : Fin (r + 1) → Fvˣ) : σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    rw [kpFinitePlaceTwistedCocycle_apply]
    exact WeilHilbertSymbol.kpFinitePlaceLocalCocycle_diagonal hζ c C.hc C.ρ C.hcoeff v t u
  let : Fintype (rootsOfUnity n Fv) := Fintype.ofFinite _
  obtain ⟨μ, μZt, hμ, hμZt, hl⟩ := kpCharacterLiftOfTrace.{0,0} (Nat.succ_pos r)
    (kpFinitePlace_natCast_ne_zero v) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    κ H c (Or.inr rfl) hd D μZ μt
  refine ⟨μ, μZt, hμ, hμZt, ?_⟩
  intro ν hν hfin X hX ω hω W _ _ π hπ hi a b ha hs h j hj
  have ht := C.isHomeomorph_twisted v D
  obtain ⟨Wt, _, _, πt, had, his, hir⟩ := C.exists_finiteTraceModel v ht ν hν hfin (X j) (hX j)
  have hg := kpFinitePlace_genuine_of_isotypic hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.property (hX j) his hir
  refine ⟨Wt, _, _, πt, his, D, ht, hl ε ω hω πt π had hπ hir hg hi ?_⟩
  intro f ft hf hm
  have he := (h f ft hf hm).eq ha hs hj
  rwa [kpIsotypicCharacter_eq μt had his hir] at he

end KPTraceCoverData
end Langlands.KazhdanPatterson
