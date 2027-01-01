import Langlands.Covering.KazhdanPatterson.KPJointLinearLetters
import Langlands.Representation.Unramified.TopHeckeOperator

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory MeasureTheory.Measure Unramified Correspondence Unramified.MinusculeCosets
open scoped ComplexConjugate
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{0} p)
private local instance : IsInvInvariant (sphericalHaar F 1) := sphericalHaar_isInvInvariant F 1
private local instance : IsMulRightInvariant (sphericalHaar F 1) := by
  rw [sphericalHaar_eq_generalLinearHaar F 1]
  exact RankinSelberg.generalLinearHaarRightInvariant F.Carrier 1
local notation "G" => GeneralLinear 2 F.Carrier
local notation "K" => sphericalOpenSubgroup F 1
local notation "μ" => sphericalHaar F 1
local notation "κ" => F.canonicalTopologicalData.ResidueField
local notation "ϖ" => F.canonicalTopologicalData.uniformizerUnit

/-- Test a local spherical letter against a function on the group. -/
def splitLetterIntegral (i : Fin 3) (s : Bool) (h : G → ℂ) : ℂ :=
  ∫ y, jointLetterTest F i s y * h y ∂μ

/-- Compact conjugation leaves the letter integral unchanged. -/
theorem splitLetterIntegral_conj (i : Fin 3) (s : Bool) (h : G → ℂ) (k : K) :
    splitLetterIntegral F i s (fun y => h (k.val * y * k.val⁻¹)) = splitLetterIntegral F i s h := by
  unfold splitLetterIntegral
  conv_rhs => rw [← integral_mul_right_eq_self _ k.val⁻¹, ← integral_mul_left_eq_self _ k.val]
  apply integral_congr_ae
  filter_upwards with x
  dsimp only
  have hr := Hecke.HeckeAlgebra.Corner.rightInvariant _ _ _ (jointLetterTest F i s) k⁻¹ (k.val * x)
  have hl := Hecke.HeckeAlgebra.Corner.leftInvariant _ _ _ (jointLetterTest F i s) k x
  exact congrArg (fun c => c * h (k.val * x * k.val⁻¹)) (hr.trans hl).symm

/-- The upper triangular representatives of the trace letter. -/
def splitTraceRep (a : CosetIndex κ 2 1) : G := labelledRep ϖ (Unramified.residueLift F) a

/-- The integral is a finite sum even without a regularity hypothesis on the
right invariant function, since its product with the letter is a step function. -/
theorem splitLetterIntegral_trace (h : G → ℂ) (hk : ∀ y k, k ∈ K → h (y*k) = h y) :
    splitLetterIntegral F 1 false h = ∑ a, h (splitTraceRep F a) := by
  classical
  let x := splitTraceRep F
  let S (a : CosetIndex κ 2 1) := (fun y => (x a)⁻¹ * y) ⁻¹' (K : Set G)
  have hm (a) : MeasurableSet (S a) := ((K).isOpen.preimage (continuous_const.mul continuous_id)).measurableSet
  have hv (a) : μ (S a) = 1 := by
    rw [measure_preimage_mul]
    exact sphericalHaar_self F 1
  have he (y : G) : jointLetterTest F 1 false y * h y =
      ∑ a, (S a).indicator (fun _ => h (x a)) y := by
    change standardHeckeElement F 1 1 y * h y = _
    rw [standardHeckeElement_apply]
    by_cases hy : y ∈ Hecke.TestFunction.doubleCosetSet K (standardDiagonal F 1 1)
    · rw [Set.indicator_of_mem hy,one_mul]
      obtain ⟨k,hk₁,b,hb,rfl⟩ := (Hecke.TestFunction.mem_doubleCosetSet _ _ _).mp hy
      rw [standardDiagonal_eq_subsetTorus]
      obtain ⟨a,ha⟩ := exists_labelledRep (Λ := κ) (σ := Unramified.residueLift F)
        (uniformizerUnit_isUniformizingElement F) (fun z hz => Unramified.exists_residueLift_lt_one F hz)
        (card_initialSegment 1 1) hk₁ hb rfl
      change CosetIndex κ 2 1 at a
      rw [Finset.sum_eq_single a]
      · rw [Set.indicator_of_mem (show _ ∈ S a from ha)]
        exact (congrArg h (mul_inv_cancel_left (x a) _)).symm.trans (hk (x a) _ ha)
      · intro c _ hn
        rw [Set.indicator_of_notMem]
        intro hc
        exact hn (labelledRep_unique (uniformizerUnit_isUniformizingElement F)
          (fun _ _ h' => Unramified.residueLift_eq_of_lt_one F h') hc ha)
      · exact fun hn => (hn (Finset.mem_univ _)).elim
    · rw [Set.indicator_of_notMem hy,zero_mul]
      symm
      refine Finset.sum_eq_zero fun a _ => Set.indicator_of_notMem (fun ha => hy ?_) _
      obtain ⟨k,hk₁,b,hb,hx⟩ := labelledRep_mem_doubleCoset (Unramified.residueLift_mem F)
        (card_initialSegment 1 1) a («ϖ» := ϖ) (n := 1)
      rw [Hecke.TestFunction.mem_doubleCosetSet,standardDiagonal_eq_subsetTorus]
      refine ⟨k,hk₁,b * ((x a)⁻¹ * y), mul_mem hb ha, ?_⟩
      rw [← mul_assoc,← hx]
      exact (mul_inv_cancel_left (x a) y).symm
  unfold splitLetterIntegral
  simp_rw [he]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_indicator_const _ (hm a),Measure.real,hv,ENNReal.toReal_one,one_smul]
  · intro a _
    exact (integrableOn_const (by rw [hv]; exact ENNReal.one_ne_top)).integrable_indicator (hm a)

/-- Collapse the labels when the value depends only on the diagonal subset. -/
theorem sum_splitTraceRep {h : CosetIndex κ 2 1 → ℂ} (f : Finset (Fin 2) → ℂ)
    (he : ∀ a, h a = f a.1.1) :
    ∑ a, h a = F.canonicalTopologicalData.residueCardinality * f {0} + f {1} := by
  have hκ : Fintype.card κ = F.canonicalTopologicalData.residueCardinality := Nat.card_eq_fintype_card.symm
  let a : {t : Finset (Fin 2) // t.card = 1} := ⟨{0},rfl⟩
  let b : {t : Finset (Fin 2) // t.card = 1} := ⟨{1},rfl⟩
  have hu : Finset.univ = ({a,b} : Finset {t : Finset (Fin 2) // t.card = 1}) := by decide
  rw [Fintype.sum_sigma,hu,Finset.sum_pair (by decide : a ≠ b)]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fun,hκ,nsmul_eq_mul,
    show Fintype.card (RadicalPairs a.val) = 1 by decide,
    show Fintype.card (RadicalPairs b.val) = 0 by decide,pow_one,pow_zero,Nat.cast_one,one_mul]
  rfl

/-- Translation for the determinant or its inverse. -/
def splitDetRep (s : Bool) : G :=
  if s then (standardDiagonal F 1 2)⁻¹ else standardDiagonal F 1 2

theorem splitLetterIntegral_det (s : Bool) (h : G → ℂ) (hk : ∀ y k, k ∈ K → h (y*k) = h y) :
    splitLetterIntegral F 2 s h = h (splitDetRep F s) := by
  let t := standardDiagonal F 1 2
  have hc (x : G) : t*x = x*t := (standardDiagonal_last_commute F (r := 1) x).eq
  have hm (x : G) : t*x ∈ Hecke.TestFunction.doubleCosetSet K t ↔ x ∈ K := by
    rw [Hecke.TestFunction.mem_doubleCosetSet]
    constructor
    · rintro ⟨a,ha,b,hb,e⟩
      rw [← hc a,mul_assoc] at e
      rw [mul_left_cancel e]
      exact mul_mem ha hb
    · intro hx
      exact ⟨1,one_mem _,x,hx,by rw [one_mul]⟩
  have he (x : G) : jointLetterTest F 2 s (splitDetRep F s * x) =
      (K : Set G).indicator (fun _ => (1 : ℂ)) x := by
    cases s
    · change standardHeckeElement F 1 2 (t*x) = _
      rw [standardHeckeElement_apply]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem ((hm _).mpr hx),Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem (mt (hm _).mp hx),Set.indicator_of_notMem hx]
    · change conj (standardHeckeElement F 1 2 (t⁻¹*x)⁻¹) = _
      rw [mul_inv_rev,inv_inv,← hc,standardHeckeElement_apply]
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem ((hm _).mpr (inv_mem hx)),Set.indicator_of_mem hx,map_one]
      · rw [Set.indicator_of_notMem (mt (hm _).mp (fun hi => hx (inv_mem_iff.mp hi))),
          Set.indicator_of_notMem hx,map_zero]
  unfold splitLetterIntegral
  rw [← integral_mul_left_eq_self _ (splitDetRep F s)]
  have eq (x : G) : jointLetterTest F 2 s (splitDetRep F s * x) * h (splitDetRep F s * x) =
      (K : Set G).indicator (fun _ => h (splitDetRep F s)) x := by
    rw [he]
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx,Set.indicator_of_mem hx,one_mul,hk _ _ hx]
    · rw [Set.indicator_of_notMem hx,Set.indicator_of_notMem hx,zero_mul]
  simp_rw [eq]
  rw [integral_indicator_const _ (K).isOpen.measurableSet,sphericalHaar_real_self,one_smul]

end Langlands.KazhdanPatterson.RankTwoMoments
