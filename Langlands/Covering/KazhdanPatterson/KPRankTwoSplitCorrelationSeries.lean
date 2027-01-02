import Langlands.Covering.KazhdanPatterson.KPRankTwoPositiveLineTrace
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitTranslationTest

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open scoped CompactlySupported ComplexConjugate
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.QuotientIntegration Langlands.Global Langlands.TraceFormula KPTraceCoverData
open Langlands.Global.GeneralLinearGroupPoints

section TestAction
variable {W H : Type} [Group H] {q : W → ℕ} {x y : W → H}
local notation "Letters" => List (W × Fin 3 × Bool)
local notation "Words" => List (W × ℕ × ℤ)
open scoped Pointwise
open Set

/-- Extend convergence of a sum at every initial point by the three letter recurrences. -/
theorem SplitTranslationAction.hasSum_tame {I X : Type} {R : H → X → X}
    {f : I → Letters → X → ℂ} {g : Letters → X → ℂ}
    (h : SplitTranslationAction R q x y g) (h' : ∀ i, SplitTranslationAction R q x y (f i))
    (hq : ∀ w, 0 < q w) (he : ∀ z, HasSum (fun i => f i [] z) (g [] z)) (l : Words) (z : X) :
    HasSum (fun i => f i (tameLetters l) z) (g (tameLetters l) z) := by
  have aux (u : Letters) (hu : ∀ a ∈ u, a.2 = (1,false) ∨ a.2.1 = 2) (t : X) :
      HasSum (fun i => f i u t) (g u t) := by
    induction u generalizing t with
    | nil => exact he t
    | cons a u ih =>
      have hi := ih (fun b hb => hu b (List.mem_cons_of_mem _ hb))
      obtain ⟨w,i,b⟩ := a
      rcases hu _ List.mem_cons_self with h1 | h2
      · change (i,b) = (1,false) at h1
        cases h1
        have hp : (Real.sqrt (q w) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (by exact_mod_cast hq w)).ne'
        have hs := ((hi (R (x w) t)).add (hi (R (y w) t))).mul_left (Real.sqrt (q w) : ℂ)
        rw [← h.trace,mul_inv_cancel_left₀ hp] at hs
        refine hs.congr_fun fun j => ?_
        rw [← (h' j).trace,mul_inv_cancel_left₀ hp]
      · change i = 2 at h2
        subst i
        cases b
        · simp only [h.det,fun j => (h' j).det]
          exact hi _
        · simp only [h.invDet,fun j => (h' j).invDet]
          exact hi _
  apply aux
  intro a ha
  obtain ⟨b,_,hb⟩ := List.mem_flatMap.mp ha
  rcases List.mem_append.mp hb with h1 | h2
  · rw [(List.mem_replicate.mp h1).2]
    exact Or.inl rfl
  · rw [(List.mem_replicate.mp h2).2]
    exact Or.inr rfl
end TestAction

open scoped Pointwise
open Set
section Correlations
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure H) [IsLocallyFiniteMeasure μ]
local notation "T" => C_c(H, ℂ)

/-- Finite linear combinations of pointwise sums of autocorrelations whose
factors in each sum have a common compact support bound. -/
def splitSeriesSpan : Submodule ℂ T :=
  Submodule.span ℂ {f | ∃ (I : Type) (u : I → T) (B : Set H), IsCompact B ∧
    (∀ i, Function.support (u i) ⊆ B) ∧
    ∀ z, HasSum (fun i => splitGroupCorrelation μ (u i) (u i) z) (f z)}

theorem support_splitGroupCorrelation {B : Set H} {u : T} (h : Function.support u ⊆ B) :
    Function.support (splitGroupCorrelation μ u u) ⊆ B * B⁻¹ := by
  intro a ha
  by_contra hn
  apply ha
  have he (z : H) : u (a*z) * conj (u z) = 0 := by
    by_contra h'
    obtain ⟨hf,hg⟩ := mul_ne_zero_iff.mp h'
    have hg' : u z ≠ 0 := fun hz => hg (by simp [hz])
    exact hn ⟨a*z,h hf,z⁻¹,inv_mem_inv.mpr (h hg'),mul_inv_cancel_right _ _⟩
  simp only [splitGroupCorrelation_apply,he,integral_zero]
end Correlations

variable (F : Type) [Field F] [NumberField F] {W : Type}
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Z" => ordinaryDiagonal F
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Λ" => Subgroup.subgroupOf Δ Z
local notation "Q" => LeftQuotient Λ
local notation "π" => leftQuotientMap Λ
local notation "D" => rationalDiagonal F
local notation "P" => splitPeriodization F
local notation "Letters" => List (W × Fin 3 × Bool)
variable [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : T2Space (Z) := (Topology.IsEmbedding.subtypeVal (p := fun x : N => x ∈ Z)).t2Space
private local instance : T1Space (Z) := T2Space.t1Space
private local instance : LocallyCompactSpace (Z) := (isClosed_splitTorus F).locallyCompactSpace
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2
private local instance : DiscreteTopology (Λ) := discreteTopology_subgroupOf Δ Z
local notation "T" => C_c(↥Z, ℂ)

/-- The uniform support bound reduces periodization at each point to one finite sum. -/
theorem hasSum_splitPeriodization {I : Type} {u : I → T} {f : T} {B : Set (↥Z)}
    (hB : IsCompact B) (hu : ∀ i, Function.support (u i) ⊆ B)
    (hf : ∀ z, HasSum (fun i => u i z) (f z)) (x : Q) :
    HasSum (fun i => P (u i) x) (P f x) := by
  classical
  induction x using Quotient.inductionOn with
  | h z =>
    have hc : IsClosed (Λ : Set (↥Z)) := Subgroup.isClosed_of_discreteTopology
    have : DiscreteTopology {x : Z // x ∈ (Λ : Set (↥Z))} := inferInstanceAs (DiscreteTopology (↥Λ))
    have hb := (hc.isClosedEmbedding_subtypeVal.isCompact_preimage
      ((Homeomorph.mulRight z).isClosedEmbedding.isCompact_preimage hB)).finite_of_discrete
    let s := hb.toFinset
    have hp (g : T) (hg : Function.support g ⊆ B) : P g (π z) = ∑ a ∈ s, g (a.val * z) := by
      have he : P g (π z) = ∑' a : Λ, g (a.val*z) := by
        rw [splitPeriodization_mk, ← (rationalDiagonalEquiv F).tsum_eq]
        rfl
      rw [he]
      refine tsum_eq_sum fun a ha => ?_
      exact of_not_not fun h => ha (hb.mem_toFinset.mpr (hg h))
    have hf' : Function.support f ⊆ B := by
      intro y hy
      by_contra h
      have hz (i : I) : u i y = 0 := of_not_not fun h' => h (hu i h')
      apply hy
      rw [← (hf y).tsum_eq]
      simp [hz]
    change HasSum (fun i => P (u i) (π z)) (P f (π z))
    simp only [hp f hf',fun i => hp (u i) (hu i)]
    exact hasSum_sum fun a _ => hf (a.val*z)

variable [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
    [MeasurableSpace (AdelicGL.determinantNormOne F 2)] [BorelSpace (AdelicGL.determinantNormOne F 2)]
private local instance : SecondCountableTopology (Z) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : BorelSpace (Z) := inferInstanceAs (BorelSpace {x : N // x ∈ Z})
variable [MeasurableSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  [BorelSpace (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))]
  {μ : Measure (↥(ordinaryDiagonal F))} [IsLocallyFiniteMeasure μ]
  {ν : Measure (LeftQuotient ((adelicDeterminantNormOneRational F 2).subgroupOf (ordinaryDiagonal F)))}
  {q : W → ℕ} {x y : W → ↥(ordinaryDiagonal F)}

private theorem positiveLineTrace_correlationWord (hν : IsCompatible Λ μ Measure.count ν)
    (hq : ∀ w, 0 < q w) (hx : ∀ w, diagonalDegree F (x w) ≠ 0)
    (hy : ∀ w, diagonalDegree F (y w) = -diagonalDegree F (x w)) (u : T) :
    PositiveLineTrace (splitWordPeriod F q
      (fun l => splitTranslationWord q x y l (splitGroupCorrelation μ u u))) := by
  let A (k : T) (l : Letters) := splitTranslationWord q x y l k
  have ha (k : T) := splitTranslationWord_action hq x y k
  have ht := positiveLineTrace_diagonalCorrelation F hν ((ha u).periodize F) hx hy
  convert ht using 1
  funext l
  have he : A (splitGroupCorrelation μ u u) (tameLetters l) =
      splitGroupCorrelation μ (A u (tameLetters l)) u := by
    ext z
    exact (ha _).eq_tame ((ha u).correlation μ (ordinaryDiagonal_commute F) u) hq (fun _ => rfl) l z
  change tameScale q l * P (A _ (tameLetters l)) (π 1) =
    tameScale q l * ∫ z, P (A u (tameLetters l)) z * conj (P u z) ∂ν
  rw [he,splitPeriodization_correlation F hν]

/-- A series of autocorrelations is allowed at the empty word. -/
theorem lineTrace_splitWordPeriod_of_series (hν : IsCompatible Λ μ Measure.count ν)
    (hq : ∀ w, 0 < q w) (hx : ∀ w, diagonalDegree F (x w) ≠ 0)
    (hy : ∀ w, diagonalDegree F (y w) = -diagonalDegree F (x w))
    (k : Letters → T)
    (hk : SplitTranslationAction (fun a z : ↥Z => z*a) q x y (fun l z => k l z))
    (h0 : k [] ∈ splitSeriesSpan μ) : LineTrace (splitWordPeriod F q k) := by
  let A (f : T) (l : Letters) := splitTranslationWord q x y l f
  suffices hs : ∀ f ∈ splitSeriesSpan μ, LineTrace (splitWordPeriod F q (A f)) by
    convert hs _ h0 using 1
    funext l
    have e : k (tameLetters l) = A (k []) (tameLetters l) := by
      ext z
      exact hk.eq_tame (splitTranslationWord_action hq x y (k [])) hq (fun _ => rfl) l z
    rw [splitWordPeriod,splitWordPeriod,e]
  intro f hf
  unfold splitSeriesSpan at hf
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨I,u,B,hB,hu,he⟩ := hf
    let b (i : I) := splitGroupCorrelation μ (u i) (u i)
    have hp : ∀ z, HasSum (fun i => P (b i) z) (P f z) :=
      hasSum_splitPeriodization F (hB.mul hB.inv)
        (fun i => support_splitGroupCorrelation μ (hu i)) he
    have ha (g : T) := (splitTranslationWord_action hq x y g).periodize F
    apply PositiveLineTrace.lineTrace
    refine positiveLineTrace_hasSum (t := fun i => splitWordPeriod F q (A (b i)))
      (fun i => positiveLineTrace_correlationWord F hν hq hx hy (u i)) ?_
    intro l
    exact ((ha f).hasSum_tame (fun i => ha (b i)) hq hp l (π 1)).mul_left (tameScale q l)
  | zero =>
    convert LineTrace.zero (A := W) using 1
    funext l
    rw [splitWordPeriod,splitPeriodization_mk]
    simp [A]
  | add f g _ _ hf hg =>
    convert hf.sub (hg.scale (-1)) using 1
    funext l
    simp only [splitWordPeriod,splitPeriodization_mk,A,map_add,
      CompactlySupportedContinuousMap.add_apply,neg_one_mul,sub_neg_eq_add]
    rw [Summable.tsum_add (summable_of_hasFiniteSupport (finite_rationalDiagonal_support F (A f (tameLetters l)) 1))
      (summable_of_hasFiniteSupport (finite_rationalDiagonal_support F (A g (tameLetters l)) 1)),mul_add]
  | smul a f _ hf =>
    convert hf.scale a using 1
    funext l
    simp only [splitWordPeriod,splitPeriodization_mk,A,map_smul,
      CompactlySupportedContinuousMap.smul_apply,smul_eq_mul,tsum_mul_left]
    rw [mul_left_comm]

end Langlands.KazhdanPatterson.RankTwoMoments
