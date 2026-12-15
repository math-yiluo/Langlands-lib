import Langlands.Covering.KazhdanPatterson.KPContractingMeasure
import Langlands.Covering.KazhdanPatterson.KPFixedCentreContractingTest

/-! # Integrating class functions against contracting double-coset tests -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Set Filter
open HarmonicAnalysis Hecke.TestFunction BaseChange Jacquet ContractingAverage
open HarmonicAnalysis.Distribution.RenardHecke
open scoped Pointwise

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G]
    [MeasurableSpace G] [BorelSpace G]

omit [T2Space G] in
private theorem coset_integral (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (t : G) {f : G → ℂ}
    (hi : ∀ k ∈ K, ∀ x : G, f (k*x*k⁻¹) = f x) (a : K) :
    (∫ x, ((a.val*t) • (K : Set G)).indicator f x ∂μ) =
      (μ.real (K : Set G) : ℂ) * avg K.toSubgroup hK (fun x => f (x*t)) := by
  let H := K.toSubgroup
  have : CompactSpace H := isCompact_iff_compactSpace.mp hK
  let : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have := isProbabilityMeasure_haarMeasure_top (H := H)
  have := isMulRightInvariant_of_compact (haarMeasure (⊤ : TopologicalSpace.PositiveCompacts H))
  let ν : Measure H := haarMeasure ⊤
  have he : avg H hK (fun x => f (x*t)) = ∫ x : H, f (a.val*t*x.val) ∂ν := by
    refine (integral_mul_right_eq_self (μ := ν) (fun x : H => f (x.val*t)) a).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with x
    change f (x.val*a.val*t) = f (a.val*t*x.val)
    rw [← hi x x.property (a.val*t*x.val)]
    congr 1
    group
  have hn : (μ.real (K : Set G) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (ne_of_gt (ENNReal.toReal_pos (ne_of_gt (K.isOpen.measure_pos μ ⟨1,K.one_mem⟩)) hK.measure_ne_top))
  rw [he,integral_probabilityHaar μ H K.isOpen hK ν (fun x => f (a.val*t*x)),
    show (H : Set G) = (K : Set G) from rfl,← mul_assoc,mul_inv_cancel₀ hn,one_mul,← integral_indicator K.isOpen.measurableSet,
    ← integral_mul_left_eq_self (μ := μ) (((a.val*t) • (K : Set G)).indicator f) (a.val*t)]
  apply integral_congr_ae
  filter_upwards with x
  have hx : a.val*t*x ∈ ((a.val*t) • (K : Set G)) ↔ x ∈ (K : Set G) := by
    rw [Set.mem_smul_set_iff_inv_smul_mem,smul_eq_mul,inv_mul_cancel_left]
  by_cases h : x ∈ (K : Set G)
  · rw [Set.indicator_of_mem (hx.mpr h),Set.indicator_of_mem h]
  · rw [Set.indicator_of_notMem (mt hx.mp h),Set.indicator_of_notMem h]

/-- The integral against the normalized double-coset test is the probability
average on a single right translate for a locally integrable class function. -/
theorem integral_kpContractingTest (μ : Measure G) [μ.IsHaarMeasure]
    (I : OpenSubgroup G) (hI : IsCompact (I : Set G)) (g : G) (k : ℕ) {f : G → ℂ}
    (hf : LocallyIntegrable f μ) (hi : ∀ a ∈ I, ∀ x : G, f (a*x*a⁻¹) = f x) :
    (∫ x, kpContractingTest μ I hI g k x * f x ∂μ) =
      avg I.toSubgroup hI (fun x => f (x*g^k)) := by
  classical
  let t := g^k
  have := finite_quotient_conjIntersectionSubgroup I hI t
  let := Fintype.ofFinite (I ⧸ conjIntersectionSubgroup I t)
  let rep : I ⧸ conjIntersectionSubgroup I t → G := fun q => ((q.out : I) : G) * t
  let s : I ⧸ conjIntersectionSubgroup I t → Set G := fun q => rep q • (I : Set G)
  have hmem_s : ∀ q x, x ∈ s q ↔ (rep q)⁻¹ * x ∈ I := fun q x => by
    simp only [s, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, SetLike.mem_coe]
  have hsub : ∀ q x, x ∈ s q → x ∈ doubleCosetSet I t := by
    intro q x hx
    have hk := (hmem_s q x).mp hx
    rw [mem_doubleCosetSet]
    refine ⟨q.out, (q.out).property, (rep q)⁻¹ * x, hk, ?_⟩
    simp only [rep]
    group
  have hunique : ∀ (a : G) (ha : a ∈ I) (b : G), b ∈ I → ∀ q,
      a * t * b ∈ s q ↔ q = QuotientGroup.mk (⟨a, ha⟩ : I) := by
    intro a ha b hb q
    rw [hmem_s]
    have e : (rep q)⁻¹ * (a * t * b) = (t⁻¹ * (((q.out : I) : G)⁻¹ * a) * t) * b := by
      simp only [rep]
      group
    rw [e]
    change _ ∈ I.toSubgroup ↔ _
    rw [I.toSubgroup.mul_mem_cancel_right hb]
    have hq : q = QuotientGroup.mk (⟨a, ha⟩ : I) ↔
        (q.out)⁻¹ * (⟨a, ha⟩ : I) ∈ conjIntersectionSubgroup I t := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      exact QuotientGroup.eq
    rw [hq, mem_conjIntersectionSubgroup]
    rfl
  have hpres : ∀ x, doubleCosetIndicator I hI t x * f x = ∑ q, (s q).indicator f x := by
    intro x
    rw [doubleCosetIndicator_apply]
    by_cases hx : x ∈ doubleCosetSet I t
    · rw [Set.indicator_of_mem hx, one_mul]
      obtain ⟨a, ha, b, hb, rfl⟩ := (mem_doubleCosetSet I t x).mp hx
      have h0 := (hunique a ha b hb (QuotientGroup.mk (⟨a, ha⟩ : I))).mpr rfl
      rw [Finset.sum_eq_single (QuotientGroup.mk (⟨a, ha⟩ : I))]
      · rw [Set.indicator_of_mem h0]
      · intro q _ hq
        exact Set.indicator_of_notMem (fun h => hq ((hunique a ha b hb q).mp h)) _
      · simp
    · rw [Set.indicator_of_notMem hx, zero_mul]
      exact (Finset.sum_eq_zero fun q _ => Set.indicator_of_notMem (fun h => hx (hsub q x h)) _).symm
  let c := (μ.real (I : Set G) : ℂ) * (Nat.card (I ⧸ conjIntersectionSubgroup I t) : ℂ)
  have hc : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr
    (ne_of_gt (ENNReal.toReal_pos (ne_of_gt (I.isOpen.measure_pos μ ⟨1,I.one_mem⟩)) hI.measure_ne_top)))
    (by exact_mod_cast Nat.card_pos.ne')
  have hp : ∀ x, kpContractingTest μ I hI g k x * f x = c⁻¹ * (∑ q, (s q).indicator f x) := by
    intro x
    change c⁻¹ * doubleCosetIndicator I hI t x * f x = _
    rw [mul_assoc,hpres]
  have hs (q : I ⧸ conjIntersectionSubgroup I t) (_ : q ∈ Finset.univ) :
      Integrable ((s q).indicator f) μ :=
    (hf.integrableOn_isCompact (hI.smul (rep q))).integrable_indicator (I.isOpen.smul (rep q)).measurableSet
  have he (q : I ⧸ conjIntersectionSubgroup I t) : (∫ x, (s q).indicator f x ∂μ) =
      (μ.real (I : Set G) : ℂ) * avg I.toSubgroup hI (fun x => f (x*t)) :=
    coset_integral μ I hI t hi q.out
  simp_rw [hp]
  rw [integral_const_mul,integral_finsetSum _ hs]
  simp only [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card]
  rw [← mul_assoc (Nat.cast _), mul_comm (Nat.cast _) (μ.real _ : ℂ), inv_mul_cancel_left₀ hc]

omit [MeasurableSpace G] [BorelSpace G] [T2Space G]
  in
private theorem uniform_upper {N M O : Subgroup G} (hN : IsClosed (N : Set G))
    (hMN : M ≤ Subgroup.normalizer N) {g : G} {K : OpenSubgroup G} (hK : IsCompact (K : Set G))
    (hb : ∀ L : OpenSubgroup G, ∃ J : OpenSubgroup G, J ≤ L ∧ IsIwahoriContraction J N M O g)
    (L : OpenSubgroup G) : ∃ s : ℕ, ∀ u ∈ K.toSubgroup ⊓ N, g^s*u*(g^s)⁻¹ ∈ L := by
  obtain ⟨J,hJ,hg⟩ := hb L
  let U (i : ℕ) := (N : Set G)ᶜ ∪ (fun x => g^i*x*(g^i)⁻¹) ⁻¹' (J : Set G)
  have ho (i : ℕ) : IsOpen (U i) := hN.isOpen_compl.union (J.isOpen.preimage (by fun_prop))
  have hd : Monotone U := by
    apply monotone_nat_of_le_succ
    intro i x hx
    by_cases h : x ∈ N
    · have hx' : g^i*x*(g^i)⁻¹ ∈ J := hx.resolve_left (fun hn => hn h)
      have hn : g^i*x*(g^i)⁻¹ ∈ N :=
        (Subgroup.mem_normalizer_iff.mp (pow_mem (hMN hg.mem_levi) i) x).mp h
      right
      change g^(i+1)*x*(g^(i+1))⁻¹ ∈ J
      rw [show g^(i+1)*x*(g^(i+1))⁻¹ = g*(g^i*x*(g^i)⁻¹)*g⁻¹ by group]
      exact (hg.upper _ ⟨hx',hn⟩).1
    · exact Or.inl h
  have hu : (K : Set G) ⊆ ⋃ i, U i := by
    intro x _
    by_cases h : x ∈ N
    · obtain ⟨i,hi⟩ := hg.exhaust x h
      exact mem_iUnion.mpr ⟨i,Or.inr hi⟩
    · exact mem_iUnion.mpr ⟨0,Or.inl h⟩
  obtain ⟨i,hi⟩ := hK.elim_directed_cover U ho hu hd.directed_le
  exact ⟨i,fun u h => hJ ((hi h.1).resolve_left fun hn => hn h.2)⟩

/-- Evaluation of a normalized contracting double-coset test on a locally
integrable measurable class function, using a basis of contractions. -/
def KPContractingIntegralStatement : Prop :=
  ∀ {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] [T2Space G]
    [SecondCountableTopology G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) {N M O : Subgroup G},
    IsClosed (N : Set G) → ∀ hM : IsClosed (M : Set G),
    M ≤ Subgroup.normalizer N → M ≤ Subgroup.normalizer O →
    ∀ (g : G) (k : ℕ), IsIwahoriContraction K N M O (g^k) → (∀ m ∈ M, g^k*m = m*g^k) →
    (∀ L : OpenSubgroup G, ∃ J : OpenSubgroup G, J ≤ L ∧ IsIwahoriContraction J N M O (g^k)) →
    ∀ {f : G → ℂ}, LocallyIntegrable f μ → Measurable f → (∀ a ∈ K, ∀ x : G, f (a*x*a⁻¹) = f x) →
    (∫ x, kpContractingTest μ K hK g k x * f x ∂μ) =
      avg (K.toSubgroup ⊓ M) (hK.inter_right hM) (fun x => f (x*g^k))

theorem kpContractingIntegral : KPContractingIntegralStatement := by
  intro G _ _ _ _ _ _ _ _ μ _ K hK N M O hN hM hMN hMO g k hg hc hb f hf hm hi
  rw [integral_kpContractingTest μ K hK g k hf hi]
  exact (contractingMeasure hK hM hMN hMO hg hc (uniform_upper hN hMN hK hb) hm hi).2

end Langlands.KazhdanPatterson
