import Langlands.Shimura.Unitary.HarrisClozelTraceSpectrum
import Langlands.Shimura.Unitary.HarrisClozelPrimeBlocks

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

open Langlands.Analysis.OperatorIdeals Langlands.Global.AdelicFunctoriality
open Langlands.Automorphic.Unramified.WeakInduction
local notation "LL" => Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)
local notation "AG" => AdelicGroupPoints F G
local notation "SB" => ∀ p : Global.FinitePlace F, SchwartzBruhat (PlaceGroupPoints F G (.inr p))
local notation "haarG" => (Measure.haar : Measure AG)
local notation "C[" w "]" => HeckeAlgebra.Corner (μp w) (U w) (hU w)

namespace TraceSpectrum
variable {hG U hU μp μinf S} (D : TraceSpectrum hG U hU μp μinf S)

/-- Use the old tests on the exceptional set and the given corner tests elsewhere. -/
def extendCorners (_D : TraceSpectrum hG U hU μp μinf S) (fs : SB)
    (a : ∀ w : AwayPlaces F S, C[w.1]) : SB :=
  fun p => if h : p ∈ S then fs p else
    Character.cornerTestFunction (μp p) (U p) (hU p) (a ⟨p, h⟩)

theorem extendCorners_old (fs : SB) (a : ∀ w : AwayPlaces F S, C[w.1])
    (p : Global.FinitePlace F) (hp : p ∈ S) : D.extendCorners fs a p = fs p :=
  dite_eq_left hp

theorem extendCorners_new (fs : SB) (a : ∀ w : AwayPlaces F S, C[w.1])
    (p : AwayPlaces F S) : D.extendCorners fs a p.1 =
      Character.cornerTestFunction (μp p.1) (U p.1) (hU p.1) (a p) :=
  dite_eq_right p.2

variable [μinf.IsHaarMeasure]
theorem hasSum_extend (B : LL →L[ℂ] LL) (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (hfinf : Integrable finf μinf) (fs : SB)
    (hf₀ : Integrable (L2Factorization.restrictedTest F G U finf fs S) haarG)
    (T : Finset (AwayPlaces F S)) (a : ∀ w : AwayPlaces F S, C[w.1])
    (hd : ∀ i, ∀ w : AwayPlaces F S, D.fixedDim i w.1 ≤ 1)
    (f : AG → ℂ) (hf : Integrable f haarG)
    (he : f = L2Factorization.restrictedTest F G U finf (D.extendCorners fs a)
      (S ∪ T.map (Function.Embedding.subtype _)))
    (htr : IsTraceClass (canonicalIntegratedAction F G hG f hf ∘L B)) :
    HasSum (fun i => D.weight B _ hf₀ i * ∏ w ∈ T, D.character i w.1 (a w))
      (operatorTrace (canonicalIntegratedAction F G hG f hf ∘L B)) :=
  D.hasSum B finf hfinf fs hf₀ T _ (D.extendCorners_old fs a) a
    (fun p _ => D.extendCorners_new fs a p) (fun i w _ => hd i w) f hf he htr

section Blocks
variable {t : Finset (Global.FinitePlace ℚ)}
local notation "Q" => AwayPlaces ℚ t
local notation "S₀" => numberFieldExceptionalPreimage (L := F) t
local notation "W" => AwayPlaces F S₀
variable (D₀ : TraceSpectrum hG U hU μp μinf (numberFieldExceptionalPreimage (L := F) t))
  {H : AwayPlaces ℚ t → Type*} [∀ q, Monoid (H q)]
  (M : ∀ q : AwayPlaces ℚ t, ∀ w : FinitePlacesAbove F q.1, H q →*
    HeckeAlgebra.Corner (μp w.1) (U w.1) (hU w.1))

/-- Character of a full block of places over one prime. -/
def blockCharacter (i : D₀.parts) (q : Q) : H q →* ℂ where
  toFun a := ∏ w : FinitePlacesAbove F q.1, D₀.character i w.1 (M q w a)
  map_one' := by simp
  map_mul' := by simp [Finset.prod_mul_distrib]

omit [μinf.IsHaarMeasure] in
theorem blockCharacter_star (q : Q) (a b : H q) (hb : ∀ w, M q w b = star (M q w a))
    (i : D₀.parts) : D₀.blockCharacter M i q b = starRingEnd ℂ (D₀.blockCharacter M i q a) := by
  change (∏ w, D₀.character i w.1 (M q w b)) = starRingEnd ℂ (∏ w, D₀.character i w.1 (M q w a))
  simp only [hb, D₀.character_star, map_prod]

omit [μinf.IsHaarMeasure] in
theorem bound_blockCharacter (q : Q) (a : H q) :
    ∃ B : ℝ, ∀ i, ‖D₀.blockCharacter M i q a‖ ≤ B := by
  refine ⟨∏ w : FinitePlacesAbove F q.1, max 1 (∫ g, ‖M q w a g‖ ∂(μp w.1)), fun i => ?_⟩
  change ‖∏ w, D₀.character i w.1 (M q w a)‖ ≤ _
  rw [_root_.norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun w _ => D₀.norm_character_le i w.1 _)

/-- A tuple of tests at each rational prime gives one corner element at every
place of the number field outside the exceptional set. -/
def blockCorners (_D : TraceSpectrum hG U hU μp μinf S₀)
    (a : ∀ q, H q) : ∀ w : W, C[w.1] :=
  assemblePrimeBlocks F t (Y := fun w => C[w.1]) fun q w => M q w (a q)

omit [μinf.IsHaarMeasure] in
theorem blockCorners_apply (a : ∀ q, H q) (q : Q) (w : FinitePlacesAbove F q.1) :
    D₀.blockCorners M a (primeBlockEquiv F t ⟨q, w⟩) = M q w (a q) :=
  assemblePrimeBlocks_apply F t (Y := fun w => C[w.1]) (fun q w => M q w (a q)) q w

theorem hasSum_blocks (B : LL →L[ℂ] LL) (finf : InfiniteAdelicGroupPoints F G → ℂ)
    (hfinf : Integrable finf μinf) (fs : SB)
    (hf₀ : Integrable (L2Factorization.restrictedTest F G U finf fs S₀) haarG)
    (T : Finset Q) (a : ∀ q, H q)
    (hd : ∀ i, ∀ w : W, D₀.fixedDim i w.1 ≤ 1)
    (f : AG → ℂ) (hf : Integrable f haarG)
    (he : f = L2Factorization.restrictedTest F G U finf (D₀.extendCorners fs (D₀.blockCorners M a))
      (numberFieldExceptionalPreimage (L := F) (t ∪ T.map (Function.Embedding.subtype _))))
    (htr : IsTraceClass (canonicalIntegratedAction F G hG f hf ∘L B)) :
    HasSum (fun i => D₀.weight B _ hf₀ i * ∏ q ∈ T, D₀.blockCharacter M i q (a q))
      (operatorTrace (canonicalIntegratedAction F G hG f hf ∘L B)) := by
  rw [← primeBlockSupport_union F t T] at he
  have h := D₀.hasSum_extend B finf hfinf fs hf₀ (primeBlockSupport F t T)
    (D₀.blockCorners M a) hd f hf he htr
  simp only [prod_primeBlockSupport, blockCorners_apply] at h
  exact h

end Blocks
end TraceSpectrum
end Langlands.Shimura.HarrisClozel
