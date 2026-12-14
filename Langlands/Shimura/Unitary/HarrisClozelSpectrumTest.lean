import Langlands.Shimura.Unitary.HarrisClozelBlockSpectrum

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

variable {hG U hU μp μinf S} (D : TraceSpectrum hG U hU μp μinf S)

/-- A fixed test on the exceptional places, with the operator used to twist the trace. -/
structure SpectrumTest where
  twist : LL →L[ℂ] LL
  inf : InfiniteAdelicGroupPoints F G → ℂ
  int_inf : Integrable inf μinf
  fin : SB
  int : Integrable (L2Factorization.restrictedTest F G U inf fin S) haarG
  dim : ∀ i, ∀ w : AwayPlaces F S, D.fixedDim i w.1 ≤ 1

namespace SpectrumTest
variable {D} (X : SpectrumTest D)

def coeff : D.parts → ℂ := D.weight X.twist _ X.int

/-- Add the indicated corner tests to the original exceptional support. -/
def extended (T : Finset (AwayPlaces F S)) (a : ∀ w : AwayPlaces F S, C[w.1]) : AG → ℂ :=
  L2Factorization.restrictedTest F G U X.inf (D.extendCorners X.fin a)
    (S ∪ T.map (Function.Embedding.subtype _))

/-- The extension is integrable and its twisted action is trace class of trace `z`. -/
def HasTrace (T : Finset (AwayPlaces F S)) (a : ∀ w : AwayPlaces F S, C[w.1]) (z : ℂ) : Prop :=
  ∃ h : Integrable (X.extended T a) haarG,
    IsTraceClass (canonicalIntegratedAction F G hG _ h ∘L X.twist) ∧
    operatorTrace (canonicalIntegratedAction F G hG _ h ∘L X.twist) = z

variable [μinf.IsHaarMeasure]
theorem hasSum (T : Finset (AwayPlaces F S)) (a : ∀ w : AwayPlaces F S, C[w.1]) {z : ℂ}
    (h : X.HasTrace T a z) :
    HasSum (fun i => X.coeff i * ∏ w ∈ T, D.character i w.1 (a w)) z := by
  obtain ⟨hf, ht, rfl⟩ := h
  exact D.hasSum_extend X.twist X.inf X.int_inf X.fin X.int T a X.dim _ hf rfl ht

theorem line (i : D.parts) (hi : X.coeff i ≠ 0) (w : AwayPlaces F S) : D.fixedDim i w.1 = 1 :=
  D.fixedDim_eq_one_of_weight_ne_zero X.twist X.inf X.int_inf X.fin X.int i hi w.1 w.2 (X.dim i w)

/-- On a summand of nonzero weight the corner acts through an algebra character. -/
def eigenvalue (i : D.parts) (hi : X.coeff i ≠ 0) (w : AwayPlaces F S) : C[w.1] →ₐ[ℂ] ℂ :=
  letI := (D.irr i).2.1.completeSpace_coe
  (D.factor i).heckeCharacter w.1 (X.line i hi w)

theorem character_eq (i : D.parts) (hi : X.coeff i ≠ 0) (w : AwayPlaces F S) :
    D.character i w.1 = (X.eigenvalue i hi w).toMonoidHom := by
  have := (D.irr i).2.1.completeSpace_coe
  exact summandCharacter_of_line (D.factor i) w.1 (X.line i hi w)

theorem fixed_ne_bot (i : D.parts) (hi : X.coeff i ≠ 0) (w : AwayPlaces F S) :
    letI := (D.irr i).2.1.completeSpace_coe
    fixedVectors ((D.factor i).ρ w.1) (U w.1).toSubgroup ≠ ⊥ := by
  have := (D.irr i).2.1.completeSpace_coe
  intro h
  have hd := X.line i hi w
  change Module.finrank ℂ (fixedVectors ((D.factor i).ρ w.1) (U w.1).toSubgroup) = 1 at hd
  rw [h, finrank_bot] at hd
  exact zero_ne_one hd

section Blocks
variable {t : Finset (Global.FinitePlace ℚ)}
  {D₀ : TraceSpectrum hG U hU μp μinf (numberFieldExceptionalPreimage (L := F) t)}
  (Y : SpectrumTest D₀) {H : AwayPlaces ℚ t → Type*} [∀ q, Monoid (H q)]
  (M : ∀ q : AwayPlaces ℚ t, ∀ w : FinitePlacesAbove F q.1, H q →*
    HeckeAlgebra.Corner (μp w.1) (U w.1) (hU w.1))
local notation "Q" => AwayPlaces ℚ t
local notation "W" => AwayPlaces F (numberFieldExceptionalPreimage (L := F) t)

theorem hasSum_blocks (T : Finset Q) (a : ∀ q, H q) {z : ℂ}
    (h : Y.HasTrace (primeBlockSupport F t T) (D₀.blockCorners M a) z) :
    HasSum (fun i => Y.coeff i * ∏ q ∈ T, D₀.blockCharacter M i q (a q)) z := by
  obtain ⟨hf, ht, rfl⟩ := h
  exact D₀.hasSum_blocks M Y.twist Y.inf Y.int_inf Y.fin Y.int T a Y.dim _ hf
    (by unfold extended; rw [primeBlockSupport_union]) ht

/-- Equality of block characters recovers each local algebra character when
products on a block separate tuples of characters. -/
theorem eigenvalue_eq_of_blocks
    (hs : ∀ (q : Q) (χ χ' : ∀ w : FinitePlacesAbove F q.1, C[w.1] →ₐ[ℂ] ℂ),
      (∀ a, (∏ w, χ w (M q w a)) = ∏ w, χ' w (M q w a)) → χ = χ')
    (i j : D₀.parts) (hi : Y.coeff i ≠ 0) (hj : Y.coeff j ≠ 0)
    (he : ∀ q : Q, D₀.blockCharacter M i q = D₀.blockCharacter M j q) (w : W) :
    Y.eigenvalue i hi w = Y.eigenvalue j hj w := by
  obtain ⟨⟨q, v⟩, rfl⟩ := (primeBlockEquiv F t).surjective w
  apply congrFun (hs q (fun u => Y.eigenvalue i hi (primeBlockEquiv F t ⟨q, u⟩))
    (fun u => Y.eigenvalue j hj (primeBlockEquiv F t ⟨q, u⟩)) _) v
  intro a
  have h (k : D₀.parts) (hk : Y.coeff k ≠ 0) :
      (∏ u, Y.eigenvalue k hk (primeBlockEquiv F t ⟨q, u⟩) (M q u a)) =
        D₀.blockCharacter M k q a := by
    change _ = ∏ u, D₀.character k u.1 (M q u a)
    refine Finset.prod_congr rfl fun u _ => ?_
    exact (DFunLike.congr_fun (Y.character_eq k hk (primeBlockEquiv F t ⟨q, u⟩)) (M q u a)).symm
  exact (h i hi).trans ((DFunLike.congr_fun (he q) a).trans (h j hj).symm)

end Blocks
end SpectrumTest
end Langlands.Shimura.HarrisClozel
