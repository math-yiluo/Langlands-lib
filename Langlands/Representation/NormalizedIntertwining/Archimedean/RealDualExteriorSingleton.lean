import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorHead
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorUpper
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentHead

/-! # The singleton bound for dual exterior translation -/
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.GeneralLinear Langlands.RealReductive
open Langlands.LocalFactor.Archimedean Langlands.Classification.SegmentProductCuspidalEmbedding
open HighestStep
open private SingleTranslation.simpleBlock from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentHead

/-- A triangular functional on an irreducible block gives the ordinary
exterior subset bound in every degree. -/
theorem DualExteriorSupport.subset {n r : ℕ} {X : Block ℝ n} {lam a : Fin n → ℂ} {c : ℂ}
    (ha : DualExteriorSupport X r c a) (hx : X.IsIrreducibleAdmissible)
    (hp : NormalizedFunctional (realBlockPairModule X).lieAction lam) :
    ∃ f : Fin r → Fin n, Function.Injective f ∧
      (List.ofFn a : Multiset ℂ) = List.ofFn (exteriorShift lam c f) := by
  let Y := realBlockPairModule X
  have hq : RealSegmentHeadMap (Y := Y) (L := Y) LinearMap.id := by
    refine ⟨⟨fun _ _ => rfl,fun _ _ => rfl⟩,Function.surjective_id,?_⟩
    intro U hk hl ht
    rw [((SingleTranslation.simpleBlock X hx).2 U hk hl).resolve_right ht]
    exact bot_le
  obtain ⟨p,hp,hd,hu⟩ := hp
  obtain ⟨f,hf,he,_⟩ := realDualExteriorHead Y X LinearMap.id p lam hq hp hd hu r c a ha
  exact ⟨f,hf,he⟩

private theorem singleton_bound {r : ℕ} {lam : Fin 2 → ℂ} {c : ℂ}
    (f : Fin r → Fin 2) (h : (lam 1 + c).re ≤ (lam 0 + c).re - 2) :
    ExteriorUpperBound (List.ofFn (exteriorShift lam c f)) 1 r (lam 0 + c) (lam 1 + c) := by
  rw [ofFn_multiset_eq_sum,Fin.sum_univ_two]
  have hl : (exteriorShift lam c f 1).re ≤ (lam 0 + c).re - 2 := by
    unfold exteriorShift
    split <;> simp only [Complex.sub_re,Complex.one_re,Complex.zero_re] <;> linarith
  constructor
  · intro z hz
    rw [Multiset.mem_add,Multiset.mem_singleton,Multiset.mem_singleton] at hz
    rcases hz with rfl|rfl
    · unfold exteriorShift
      split
      · right; simp
      · left; simp
    · right; linarith
  intro hcap
  have h0 : ∃ j, f j = 0 := by
    by_contra hh
    have ht := hcap _ (Multiset.mem_add.mpr (Or.inl (Multiset.mem_singleton_self _)))
    rw [exteriorShift,ite_eq_right hh,sub_zero] at ht
    linarith
  have htop : exteriorShift lam c f 0 = lam 0 + c - 1 := by rw [exteriorShift,ite_eq_left h0]
  obtain ⟨j,hj⟩ := h0
  refine ⟨⟨{exteriorShift lam c f 1},by rw [htop],?_⟩,Nat.succ_le_of_lt ((Nat.zero_le j.val).trans_lt j.isLt),?_⟩
  · intro z hz
    rwa [Multiset.mem_singleton.mp hz]
  · intro hr
    have h1 : ¬ ∃ i, f i = 1 := by
      rintro ⟨i,hi⟩
      have he : i = j := by omega
      rw [he,hj] at hi
      exact zero_ne_one hi
    rw [htop,exteriorShift,ite_eq_right h1,sub_zero]
    simp [realSegmentComplexString]

/-- For a real discrete series of weight at least two the upper member of
the pair can disappear only at positive degree. At degree one this determines
both exponents. -/
def RealDualExteriorSingleton : Prop :=
  ∀ (δ : Block ℝ 2) (d : ComplexCharacterData) (c : ℂ),
    δ.IsIrreducibleAdmissible → (∃ t, IsDiscreteSeriesBlock realParameterSystem δ t) →
    IsRealLanglandsParameter δ [.induced d] → 2 ≤ d.weight →
    DualExteriorUpper δ 1 c (d.exponent + d.weight / 2 + c) (d.exponent - d.weight / 2 + c)

#check RealDualExteriorSingleton

theorem realDualExteriorSingleton : RealDualExteriorSingleton := by
  intro δ d c hδ hds hd hw r a ha
  let lam := interleaved 2 (d.exponent + d.weight / 2) (d.exponent - d.weight / 2)
  have hp : NormalizedFunctional (realBlockPairModule δ).lieAction lam := by
    have h := segmentQuotient_functional hδ hds hd (by omega)
      (isSegmentQuotient_self_zero δ hδ (by decide) rfl)
    simpa only [Nat.cast_zero,neg_zero,zero_div,Complex.ofReal_zero,add_zero,lam] using h
  have h0 : lam 0 = d.exponent + d.weight / 2 := by norm_num [lam,interleaved]
  have h1 : lam 1 = d.exponent - d.weight / 2 := by norm_num [lam,interleaved]
  obtain ⟨f,_,he⟩ := ha.subset hδ hp
  rw [he,← h0,← h1]
  apply singleton_bound
  rw [h0,h1]
  simp only [Complex.add_re,Complex.sub_re,Complex.div_ofNat_re,Complex.intCast_re]
  linarith [show (2 : ℝ) ≤ d.weight by exact_mod_cast hw]

end Langlands.NormalizedIntertwining.Archimedean
