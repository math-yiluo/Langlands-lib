import Langlands.Shimura.Unitary.HarrisClozelSummandScalar
import Langlands.TraceFormula.GroupSchemeL2ExactRestrictedTraceFactorizationProof
import Langlands.TraceFormula.CanonicalCompactL2Decomposition

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization Langlands.Hecke

namespace Langlands.Shimura.HarrisClozel

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [∀ v : Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F G (.inr v))]
  (hG : IsConnectedReductive G)
  (U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure] (μinf : Measure (InfiniteAdelicGroupPoints F G))
  (S : Finset (Global.FinitePlace F))

open Langlands.Analysis.OperatorIdeals
local notation "L" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
local notation "AG" => AdelicGroupPoints F G
local notation "SB" => ∀ p : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p))
local notation "haarG" => (Measure.haar : Measure AG)

/-- A fixed decomposition and local factors for varying tests at places outside `S`. -/
structure TraceSpectrum where
  integral : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup)
  eventual : ∀ g : AG, ∀ᶠ v : Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v
  vol : ∀ p ∉ S, μp p (U p) = 1
  parts : Set (Submodule ℂ L)
  irr : ∀ i : parts, IsIrreducibleInvariantSubspace (Rb F G hG) i.val
  sum : IsHilbertSum ℂ (fun i : parts => ↥i.val) (fun i => i.val.subtypeₗᵢ)
  factor : ∀ i : parts, letI := (irr i).2.1.completeSpace_coe;
                         SummandFactorization hG U hU μp μinf i.val

theorem nonempty_traceSpectrum [μinf.IsHaarMeasure]
    (hc : CompactSpace (RestrictionSplitCentre.CanonicalQuotient F G))
    (hint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hev : ∀ g : AG, ∀ᶠ v : Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (hv : ∀ p ∉ S, μp p (U p) = 1) : Nonempty (TraceSpectrum hG U hU μp μinf S) := by
  obtain ⟨parts, hirr, hsum, -⟩ := canonicalCompactL2Decomposition hG hc
  refine ⟨⟨hint, hev, hv, parts, fun i => hirr i.1 i.2, hsum, ?_⟩⟩
  intro i
  have h := hirr i.1 i.2
  have := h.2.1.completeSpace_coe
  exact (nonempty_summandFactorization hG U hU μp μinf groupSchemeL2ExactRestrictedTraceFactorization
    hint hev (Filter.eventually_cofinite.mpr (S.finite_toSet.subset fun p hp =>
      by_contra fun hn => hp (hv p hn))) i.1 ⟨h.2.1, h.1, h.2.2⟩).some

namespace TraceSpectrum

variable {hG U hU μp μinf S} (D : TraceSpectrum hG U hU μp μinf S)

/-- The coefficient of an irreducible summand in the trace at a fixed test. -/
def weight (B : L →L[ℂ] L) (f : AG → ℂ) (hf : Integrable f haarG) (i : D.parts) : ℂ :=
  letI := (D.irr i).2.1.completeSpace_coe
  compressionWeight hG B f hf i.val

/-- Fixed-space dimension of the local factor of a summand. -/
def fixedDim (i : D.parts) (p : Global.FinitePlace F) : ℕ :=
  letI := (D.irr i).2.1.completeSpace_coe
  Module.finrank ℂ (fixedVectors ((D.factor i).ρ p) (U p).toSubgroup)

/-- The local character used to compute moments. -/
def character (i : D.parts) (p : Global.FinitePlace F) :
    HeckeAlgebra.Corner (μp p) (U p) (hU p) →* ℂ :=
  letI := (D.irr i).2.1.completeSpace_coe
  summandCharacter (D.factor i) p

variable [μinf.IsHaarMeasure]

theorem fixedDim_eq_one_of_weight_ne_zero (B : L →L[ℂ] L)
    (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (fs : SB) (hf : Integrable (restrictedTest F G U finf fs S) haarG)
    (i : D.parts) (hne : D.weight B _ hf i ≠ 0)
    (p : Global.FinitePlace F) (hp : p ∉ S) (hd : D.fixedDim i p ≤ 1) : D.fixedDim i p = 1 := by
  by_contra hm
  have hz : D.fixedDim i p = 0 := by omega
  have := (D.irr i).2.1.completeSpace_coe
  let fs' : SB := fun q => if q = p then HeckeAlgebra.toTestFunction (μp q)
    (HeckeAlgebra.normalizedIndicator (μp q) (U q) (hU q)) else fs q
  have hs : {p} ⊆ insert p S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have he : restrictedTest F G U finf fs' (insert p S) = restrictedTest F G U finf fs S := by
    rw [restrictedTest_eq_sdiff U finf fs fs' (insert p S) {p} hs
      (fun q hq => ite_eq_right (by simpa using hq)) (by
        intro q hq y
        obtain rfl := Finset.mem_singleton.mp hq
        simp only [fs', ite_true]
        exact normalizedIndicator_apply_of_measure_eq_one U q (μp q) (hU q) (D.vol q hp) y)]
    rw [show insert p S \ {p} = S by ext q; simp; grind]
  have hf' : Integrable (restrictedTest F G U finf fs' (insert p S)) haarG := he.symm ▸ hf
  have h := operatorTrace_summandCompression_restrictedTest U hG hU D.integral D.eventual μp μinf
    S D.vol i.val (D.irr i).2.2.1 (insert p S) {p} (Finset.subset_insert _ _) hs finf hfinf fs' fs'
    (fun _ _ => rfl) (fun _ => 0) (by
      intro q hq x hx
      obtain rfl := Finset.mem_singleton.mp hq
      simp only [fs', ite_true, zero_smul]
      exact placeHeckeOperator_indicator_zero (D.factor i) (D.irr i) q hz x hx) hf' hf' B
  rw [Finset.prod_singleton, zero_mul] at h
  apply hne
  have hc : canonicalIntegratedAction F G hG _ hf' = canonicalIntegratedAction F G hG _ hf := by
    congr 1
  unfold weight compressionWeight
  rw [← hc]
  exact h

/-- Trace moments of a fixed decomposition after adjoining corner tests. -/
theorem hasSum (B : L →L[ℂ] L) (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (hfinf : Integrable finf μinf) (fs₀ : SB)
    (hf₀ : Integrable (restrictedTest F G U finf fs₀ S) haarG)
    (T : Finset {p // p ∉ S}) (fs : SB) (hfs : ∀ p ∈ S, fs p = fs₀ p)
    (a : ∀ p : {p // p ∉ S}, HeckeAlgebra.Corner (μp p.1) (U p.1) (hU p.1))
    (ha : ∀ p ∈ T, fs p.1 = Character.cornerTestFunction (μp p.1) (U p.1) (hU p.1) (a p))
    (hd : ∀ i, ∀ p ∈ T, D.fixedDim i p.1 ≤ 1)
    (f : AG → ℂ) (hf : Integrable f haarG)
    (he : f = restrictedTest F G U finf fs (S ∪ T.map (Function.Embedding.subtype _)))
    (htr : IsTraceClass (canonicalIntegratedAction F G hG f hf ∘L B)) :
    HasSum (fun i => D.weight B _ hf₀ i * ∏ p ∈ T, D.character i p.1 (a p))
      (operatorTrace (canonicalIntegratedAction F G hG f hf ∘L B)) := by
  let _ : ∀ i : D.parts, CompleteSpace i.val := fun i => (D.irr i).2.1.completeSpace_coe
  refine hasSum_traceMoments hG U hU μp D.integral D.eventual μinf S D.vol
    (fun i : D.parts => i.val) D.sum (fun i => (D.irr i).2.2.1) B finf hfinf fs₀ hf₀
    T fs hfs (fun i p => D.character i p.1 (a p)) ?_ f hf he htr
  intro i p hp
  rw [ha p hp]
  exact placeHeckeOperator_corner (D.factor i) (D.irr i) p.1 (hd i p hp) (a p)

omit [μinf.IsHaarMeasure] in
theorem summable_weight (B : L →L[ℂ] L) (f : AG → ℂ) (hf : Integrable f haarG)
    (htr : IsTraceClass (canonicalIntegratedAction F G hG f hf ∘L B)) :
    Summable (D.weight B f hf) := by
  let _ : ∀ i : D.parts, CompleteSpace i.val := fun i => (D.irr i).2.1.completeSpace_coe
  exact (hilbertSum_trace_hasSum (fun i : D.parts => i.val) D.sum _ htr).2.summable

omit [μinf.IsHaarMeasure] in
theorem character_star (i : D.parts) (p : Global.FinitePlace F)
    (a : HeckeAlgebra.Corner (μp p) (U p) (hU p)) :
    D.character i p (star a) = starRingEnd ℂ (D.character i p a) := by
  have := (D.irr i).2.1.completeSpace_coe
  exact summandCharacter_star (D.factor i) p a

omit [μinf.IsHaarMeasure] in
theorem norm_character_le (i : D.parts) (p : Global.FinitePlace F)
    (a : HeckeAlgebra.Corner (μp p) (U p) (hU p)) :
    ‖D.character i p a‖ ≤ max 1 (∫ g, ‖a g‖ ∂(μp p)) := by
  have := (D.irr i).2.1.completeSpace_coe
  exact norm_summandCharacter_le (D.factor i) p a

end TraceSpectrum
end Langlands.Shimura.HarrisClozel
