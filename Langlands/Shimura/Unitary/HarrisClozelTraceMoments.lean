import Langlands.TraceFormula.IsotypicHeckeFactorization
import Langlands.Analysis.HilbertSumTraceProof

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis Langlands.Analysis Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula Langlands.TraceFormula.L2Factorization Langlands.Hecke

namespace Langlands.Shimura.HarrisClozel

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G)
  (U : ∀ v : Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr v)))
  (hU : ∀ v, IsCompact (U v : Set (PlaceGroupPoints F G (.inr v))))
  (μp : ∀ v : Global.FinitePlace F, Measure (PlaceGroupPoints F G (.inr v)))
  [∀ v, (μp v).IsHaarMeasure]

local notation "L" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
local notation "AG" => AdelicGroupPoints F G
local notation "SB" => ∀ p : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p))
local notation "haarG" => (Measure.haar : Measure AG)

/-- The trace of the compression at the fixed test, with a possible twist on the right. -/
def compressionWeight (B : L →L[ℂ] L) (f : AG → ℂ) (hf : Integrable f haarG)
    (C : Submodule ℂ L) [CompleteSpace C] : ℂ :=
  operatorTrace (summandCompression C (canonicalIntegratedAction F G hG f hf ∘L B))

private theorem action_congr {f g : AG → ℂ} (h : f = g) (hf : Integrable f haarG)
    (hg : Integrable g haarG) :
    canonicalIntegratedAction F G hG f hf = canonicalIntegratedAction F G hG g hg := by
  subst g
  rfl

omit [LocallyOfFiniteType G.X.hom] in
private theorem restricted_eq_on (finf : InfiniteAdelicGroupPoints F G → ℂ) (fs fs' : SB)
    (S : Finset (Global.FinitePlace F)) (h : ∀ p ∈ S, fs p = fs' p) :
    restrictedTest F G U finf fs S = restrictedTest F G U finf fs' S := by
  funext x
  unfold restrictedTest
  simp only [Set.indicator_apply]
  congr 2
  exact Finset.prod_congr rfl fun p hp => by rw [h p hp]

/-- Extend a fixed test by finitely many local factors acting by scalars relative to
level averaging. The resulting trace is a sum of moments of the original compression
weights, for any bounded operator on the right. -/
theorem hasSum_traceMoments
    (hUint : IsUniformlyIntegral F G (extendFinite F G fun v => (U v).toSubgroup))
    (hii : ∀ g : AG, ∀ᶠ v : Global.FinitePlace F in Filter.cofinite, atPlace F G (.inr v) g ∈ U v)
    (μinf : Measure (InfiniteAdelicGroupPoints F G)) [μinf.IsHaarMeasure]
    (S : Finset (Global.FinitePlace F)) (hvol : ∀ p ∉ S, μp p (U p) = 1)
    {I : Type*} (C : I → Submodule ℂ L) [∀ i, CompleteSpace (C i)]
    (hsum : IsHilbertSum ℂ (fun i => C i) (fun i => (C i).subtypeₗᵢ))
    (hC : ∀ i g, ∀ x ∈ C i, Rb F G hG g x ∈ C i)
    (B : L →L[ℂ] L) (finf : InfiniteAdelicGroupPoints F G → ℂ) (hfinf : Integrable finf μinf)
    (fs₀ : SB) (hf₀ : Integrable (restrictedTest F G U finf fs₀ S) haarG)
    (T : Finset {p // p ∉ S}) (fs : SB) (hfs : ∀ p ∈ S, fs p = fs₀ p)
    (a : I → {p // p ∉ S} → ℂ)
    (ha : ∀ i, ∀ p ∈ T, ∀ x ∈ C i, placeHeckeOperator hG p.1 (μp p.1) (fs p.1) x =
      a i p • placeHeckeOperator hG p.1 (μp p.1) (HeckeAlgebra.toTestFunction (μp p.1)
        (HeckeAlgebra.normalizedIndicator (μp p.1) (U p.1) (hU p.1))) x)
    (f : AG → ℂ) (hf : Integrable f haarG)
    (he : f = restrictedTest F G U finf fs (S ∪ T.map (Function.Embedding.subtype _)))
    (htr : IsTraceClass (canonicalIntegratedAction F G hG f hf ∘L B)) :
    HasSum (fun i => compressionWeight hG B _ hf₀ (C i) * ∏ p ∈ T, a i p)
      (operatorTrace (canonicalIntegratedAction F G hG f hf ∘L B)) := by
  subst f
  let e := Function.Embedding.subtype (fun p => p ∉ S)
  let V := T.map e
  have hv : ∀ p ∈ V, p ∉ S := by
    intro p hp
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hp
    exact v.2
  let fs' : SB := fun p => if p ∈ V then HeckeAlgebra.toTestFunction (μp p)
    (HeckeAlgebra.normalizedIndicator (μp p) (U p) (hU p)) else fs p
  have heq : restrictedTest F G U finf fs' (S ∪ V) = restrictedTest F G U finf fs₀ S := by
    rw [restrictedTest_eq_sdiff U finf fs fs' (S ∪ V) V Finset.subset_union_right
      (fun p hp => ite_eq_right hp) (fun p hp y => by
        simp only [fs', ite_eq_left hp]
        exact normalizedIndicator_apply_of_measure_eq_one U p (μp p) (hU p) (hvol p (hv p hp)) y)]
    have he : (S ∪ V) \ V = S := by ext p; simp; grind
    rw [he]
    exact restricted_eq_on U finf fs fs₀ S hfs
  have hf' : Integrable (restrictedTest F G U finf fs' (S ∪ V)) haarG := heq.symm ▸ hf₀
  refine (hilbertSum_trace_hasSum C hsum _ htr).2.congr_fun ?_
  intro i
  let z : Global.FinitePlace F → ℂ := fun p => if hp : p ∉ S then a i ⟨p, hp⟩ else 1
  have hz : ∏ p ∈ V, z p = ∏ p ∈ T, a i p := by
    rw [show V = T.map e from rfl, Finset.prod_map]
    exact Finset.prod_congr rfl fun p _ => dite_eq_left p.2
  have h := operatorTrace_summandCompression_restrictedTest U hG hU hUint hii μp μinf S hvol
    (C i) (hC i) (S ∪ V) V Finset.subset_union_left Finset.subset_union_right finf hfinf fs fs'
    (fun p hp => (ite_eq_right hp).symm) z (by
      intro p hp x hx
      have hp' := hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hp
      simp only [fs', ite_eq_left hp', z, dite_eq_left (show e v ∉ S from v.2)]
      exact ha i v hv x hx) hf hf' B
  rw [hz, action_congr hG heq hf' hf₀, mul_comm] at h
  exact h.symm

end Langlands.Shimura.HarrisClozel
