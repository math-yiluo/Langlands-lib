import Langlands.Stabilization.Ordinary.Local.DegreeOneHecke
import Langlands.Stabilization.Ordinary.Local.PrimitiveTranslateProof
import Langlands.Galois.FinitePlaceResidueCharacteristic
import Langlands.Global.IdeleClosedSubgroupDensity
import Langlands.Global.Factors.HeckeMultiplicativeProductFormula
import Mathlib.NumberTheory.NumberField.Ideal.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Langlands.Galois.PureWeightParity

open Filter Topology Langlands.Global Langlands.Global.HeckeFunctionalEquation
open scoped NumberField

noncomputable section

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace DegreeOneHecke

open Langlands.GaloisRepresentation (residueCharacteristic residueCharacteristic_prime finite_setOf_residueCharacteristic_eq)

variable {K : Type u} [Field K] [NumberField K]

omit [NumberField K] in
private theorem mem_iff (v : FinitePlace K) (n : ℕ) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ residueCharacteristic v ∣ n := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact CharP.cast_eq_zero_iff (𝓞 K ⧸ v.asIdeal) _ _

private theorem denominator {p : ℕ} (hp : p.Prime) (B : Finset (FinitePlace K)) :
    ∃ n : ℕ, ¬p ∣ n ∧ ∀ v ∈ B, residueCharacteristic v ≠ p → residueCharacteristic v ∣ n := by
  classical
  induction B using Finset.induction_on with
  | empty => exact ⟨1, hp.not_dvd_one, by simp⟩
  | @insert v B _ ih =>
    obtain ⟨n, hn, hB⟩ := ih
    by_cases hv : residueCharacteristic v = p
    · refine ⟨n, hn, ?_⟩
      simp only [Finset.forall_mem_insert, hv, ne_eq, not_true_eq_false, false_implies,
        true_and]
      exact hB
    · refine ⟨residueCharacteristic v * n, fun h => ?_, ?_⟩
      · exact (hp.dvd_mul.mp h).elim
          (fun h' => hv ((Nat.prime_dvd_prime_iff_eq hp (residueCharacteristic_prime v)).mp h').symm) hn
      · intro w hw hw'
        rcases Finset.mem_insert.mp hw with rfl | h
        · exact dvd_mul_right _ _
        · exact dvd_mul_of_dvd_right (hB w h hw') _

private theorem norm_lt (v : FinitePlace K) {n : ℕ} (hn : residueCharacteristic v ∣ n) :
    ‖(n : FiniteCompletion K v)‖ < 1 := by
  simpa only [map_natCast] using
    (NumberField.FinitePlace.norm_lt_one_iff_mem K v n).mpr ((mem_iff v n).mpr hn)

private theorem norm_one (v : FinitePlace K) {n : ℕ} (hn : ¬residueCharacteristic v ∣ n) :
    ‖(n : FiniteCompletion K v)‖ = 1 := by
  simpa only [map_natCast] using
    (NumberField.FinitePlace.norm_eq_one_iff_notMem K v n).mpr ((mem_iff v n).not.mpr hn)

omit [NumberField K] in
private theorem norm_inf (v : InfinitePlace K) (n : ℕ) :
    ‖(n : InfiniteCompletion K v)‖ = (n : ℝ) := by
  rw [← map_natCast (algebraMap K (InfiniteCompletion K v))]
  refine (NumberField.InfinitePlace.Completion.norm_coe v ((WithAbs.equiv v.1).symm (n : K))).trans ?_
  rw [RingEquiv.apply_symm_apply, ← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]

section Limits

variable {L : Type*} [NormedField L]

private def ratio {E : Type*} [Field E] (x y : E) (m n k : ℕ) : E :=
  ((n : E) ^ k * x + (m : E) ^ k) / ((n : E) ^ k * y + (m : E) ^ k)

private theorem map_ratio {E : Type*} [Field E] (f : E →+* L) (x y : E) (m n k : ℕ) :
    f (ratio x y m n k) = ratio (f x) (f y) m n k := by
  simp only [ratio, map_div₀, map_add, map_mul, map_pow, map_natCast]

private theorem near_target (x y : L) (hy : y ≠ 0) {m n : ℕ}
    (h : ‖(m : L)‖ < ‖(n : L)‖) :
    Tendsto (ratio x y m n) atTop (𝓝 (x / y)) := by
  have hn := (norm_nonneg _).trans_lt h
  have hd := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖(m : L) / n‖ < 1 by rw [norm_div, div_lt_one hn]; exact h)
  have ha (a : L) : Tendsto (fun k => a + ((m : L) / n) ^ k) atTop (𝓝 a) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hd
  refine ((ha x).div (ha y) hy).congr' (Eventually.of_forall fun k => ?_)
  have hn' := pow_ne_zero k (norm_pos_iff.mp hn)
  simp only [ratio, div_pow, Pi.div_apply]
  rw [← div_div_div_cancel_right₀ hn' ((n : L) ^ k * x + (m : L) ^ k),
    add_div _ _ ((n : L) ^ k), add_div _ _ ((n : L) ^ k),
    mul_div_cancel_left₀ _ hn', mul_div_cancel_left₀ _ hn']

private theorem near_one (x y : L) {m n : ℕ} (h : ‖(n : L)‖ < ‖(m : L)‖) :
    Tendsto (ratio x y m n) atTop (𝓝 1) := by
  have hm := (norm_nonneg _).trans_lt h
  have hd := tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    (show ‖(n : L) / m‖ < 1 by rw [norm_div, div_lt_one hm]; exact h)
  have ha (a : L) : Tendsto (fun k => ((n : L) / m) ^ k * a + 1) atTop (𝓝 1) := by
    simpa only [zero_mul, zero_add] using (hd.mul_const a).add_const 1
  rw [← div_one (1 : L)]
  refine ((ha x).div (ha y) one_ne_zero).congr' (Eventually.of_forall fun k => ?_)
  have hm' := pow_ne_zero k (norm_pos_iff.mp hm)
  simp only [ratio, div_pow, div_mul_eq_mul_div₀, Pi.div_apply]
  rw [← div_div_div_cancel_right₀ hm' ((n : L) ^ k * x + (m : L) ^ k),
    add_div _ _ ((m : L) ^ k), add_div _ _ ((m : L) ^ k), div_self hm']

open scoped Classical in
private def asUnit {E : Type*} [Field E] (x : E) : Eˣ :=
  if h : x = 0 then 1 else Units.mk0 x h

private theorem val_asUnit {E : Type*} [Field E] {x : E} (hx : x ≠ 0) :
    (asUnit x : E) = x := by simp [asUnit, hx]

private theorem limit_character {E : Type*} [Field E] (f : E →+* L) (χ : Lˣ →ₜ* ℂˣ)
    (g : ℕ → E) (b : Lˣ) (h : Tendsto (fun k => f (g k)) atTop (𝓝 (b : L))) :
    Tendsto (fun k => χ (Units.map f.toMonoidHom (asUnit (g k)))) atTop (𝓝 (χ b)) := by
  refine χ.continuous.continuousAt.tendsto.comp ?_
  rw [Units.isEmbedding_val₀.tendsto_nhds_iff]
  refine h.congr' ?_
  filter_upwards [h.eventually_ne b.ne_zero] with k hk
  change f (g k) = f (asUnit (g k) : E)
  exact congrArg f (val_asUnit (x := g k) (fun he =>
    hk ((congrArg f he).trans (map_zero f)))).symm

end Limits

private theorem unit_of_ratio (v : FinitePlace K) (x y : 𝓞 K) (m n k : ℕ)
    (hu : (n : 𝓞 K) ^ k * x + (m : 𝓞 K) ^ k ∉ v.asIdeal ∧
      (n : 𝓞 K) ^ k * y + (m : 𝓞 K) ^ k ∉ v.asIdeal) :
    (finiteIdeleProjection K v (diagonalUnits K (asUnit (ratio (x : K) (y : K) m n k)))) ∈
      (v.adicCompletionIntegers K).units := by
  rw [IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
  refine (v.valuedAdicCompletion_eq_valuation' (asUnit (ratio (x : K) (y : K) m n k) : K)).trans ?_
  have H : v.valuation K (ratio (x : K) (y : K) m n k) = 1 := by
    have ht (z : 𝓞 K) (hz : (n : 𝓞 K) ^ k * z + (m : 𝓞 K) ^ k ∉ v.asIdeal) :
        v.valuation K ((n : K) ^ k * (z : K) + (m : K) ^ k) = 1 := by
      simpa only [map_add, map_mul, map_pow, map_natCast] using
        (v.valuation_eq_one_iff_notMem (K := K)).mpr hz
    rw [ratio, map_div₀, ht x hu.1, ht y hu.2, div_one]
  rw [val_asUnit, H]
  intro he
  rw [he, map_zero] at H
  exact zero_ne_one H

private theorem outside (χ : HeckeCharacter K) (x y : 𝓞 K) {p : ℕ} (hp : p.Prime)
    (v : FinitePlace K) (hv : residueCharacteristic v ≠ p) (hur : χ.IsUnramifiedAt v)
    (hχ : v.asIdeal.absNorm.Prime → χ.finiteComponent v = 1)
    (ht : ¬v.asIdeal.absNorm.Prime → ∀ m n : ℤ, (n : 𝓞 K) ∉ v.asIdeal →
      (n : 𝓞 K) * x + m ∉ v.asIdeal ∧ (n : 𝓞 K) * y + m ∉ v.asIdeal)
    (e n k : ℕ) :
    χ.finiteComponent v (finiteIdeleProjection K v
      (diagonalUnits K (asUnit (ratio (x : K) (y : K) (p ^ e) n k)))) = 1 := by
  by_cases h : v.asIdeal.absNorm.Prime
  · rw [hχ h]; rfl
  apply hur
  apply unit_of_ratio
  by_cases hn : (n : 𝓞 K) ^ k ∈ v.asIdeal
  · have H (z : 𝓞 K) : (n : 𝓞 K) ^ k * z + ((p ^ e : ℕ) : 𝓞 K) ^ k ∉ v.asIdeal := by
      intro hh
      have hd := v.asIdeal.sub_mem hh (Ideal.mul_mem_right z _ hn)
      rw [add_sub_cancel_left, ← Nat.cast_pow, mem_iff] at hd
      exact hv ((Nat.prime_dvd_prime_iff_eq (residueCharacteristic_prime v) hp).mp
        ((residueCharacteristic_prime v).dvd_of_dvd_pow ((residueCharacteristic_prime v).dvd_of_dvd_pow hd)))
    exact ⟨H x, H y⟩
  · simpa only [Int.cast_pow, Int.cast_natCast, Nat.cast_pow] using
      ht h (((p : ℤ) ^ e) ^ k) ((n : ℤ) ^ k) (by simpa only [Int.cast_pow, Int.cast_natCast])

private theorem fixed_product (χ : HeckeCharacter K) (a : Kˣ) (B : Finset (FinitePlace K))
    (hout : ∀ v ∉ B, χ.finiteComponent v (finiteIdeleProjection K v (diagonalUnits K a)) = 1) :
    (∏ v : InfinitePlace K, χ.infiniteComponent v (infiniteIdeleProjection K v (diagonalUnits K a))) *
      ∏ v ∈ B, χ.finiteComponent v (finiteIdeleProjection K v (diagonalUnits K a)) = 1 := by
  classical
  let S := B ∪ (multiplicativeIntegralControl χ ∪ nonunitPlaces (diagonalUnits K a))
  have hB : B ⊆ S := Finset.subset_union_left
  rw [Finset.prod_subset hB (fun v _ hv => hout v hv)]
  exact diagonal_multiplicative_product χ a S
    (Finset.subset_union_left.trans Finset.subset_union_right)
    (Finset.subset_union_right.trans Finset.subset_union_right)

private theorem infinite_limit (χ : HeckeCharacter K) (x y : K) {m n : ℕ} (h : n < m)
    (v : InfinitePlace K) :
    Tendsto (fun k => χ.infiniteComponent v (infiniteIdeleProjection K v
      (diagonalUnits K (asUnit (ratio x y m n k))))) atTop (𝓝 1) := by
  rw [← map_one (χ.infiniteComponent v)]
  refine limit_character (algebraMap K (InfiniteCompletion K v)) (χ.infiniteComponent v)
    (ratio x y m n) 1 ?_
  simp only [map_ratio, Units.val_one]
  exact near_one _ _ (by rw [norm_inf, norm_inf]; exact_mod_cast h)

private theorem finite_limit (χ : HeckeCharacter K) (a : Kˣ) (x y : K) (hy : y ≠ 0)
    (hx : x = a * y) {p m n : ℕ} (hm : p ∣ m) (hn : ¬p ∣ n) (v : FinitePlace K)
    (hv : residueCharacteristic v ≠ p →
      residueCharacteristic v ∣ n ∧ ¬residueCharacteristic v ∣ m) :
    Tendsto (fun k => χ.finiteComponent v (finiteIdeleProjection K v
      (diagonalUnits K (asUnit (ratio x y m n k))))) atTop
      (𝓝 (if residueCharacteristic v = p then
        χ.finiteComponent v (finiteIdeleProjection K v (diagonalUnits K a)) else 1)) := by
  let f := algebraMap K (FiniteCompletion K v)
  split_ifs with h
  · refine limit_character f (χ.finiteComponent v) (ratio x y m n)
      (Units.map f.toMonoidHom a) ?_
    change Tendsto _ _ (𝓝 (f (a : K)))
    have hy' : f y ≠ 0 := fun he => hy (f.injective (he.trans (map_zero f).symm))
    have ht := near_target (f x) (f y) hy' (m := m) (n := n) (by
      rw [norm_one v (show ¬residueCharacteristic v ∣ n by rwa [h])]
      exact norm_lt v (by rwa [h]))
    simp only [map_ratio]
    rwa [show f x / f y = f (a : K) by rw [hx, map_mul, mul_div_cancel_right₀ _ hy']] at ht
  · rw [← map_one (χ.finiteComponent v)]
    refine limit_character f (χ.finiteComponent v) (ratio x y m n) 1 ?_
    simp only [map_ratio, Units.val_one]
    exact near_one _ _ (by rw [norm_one v (hv h).2]; exact norm_lt v (hv h).1)

private theorem product_over_prime (χ : HeckeCharacter K)
    (hχ : ∀ᶠ v : FinitePlace K in cofinite, v.asIdeal.absNorm.Prime → χ.finiteComponent v = 1)
    {p : ℕ} (hp : p.Prime) (P : Finset (FinitePlace K))
    (hP : ∀ v, v ∈ P ↔ residueCharacteristic v = p)
    (a : Kˣ) :
    ∏ v ∈ P, χ.finiteComponent v (finiteIdeleProjection K v (diagonalUnits K a)) = 1 := by
  classical
  obtain ⟨x,y,hy,hx,ht⟩ := primitiveTranslate K a
  obtain ⟨S, hS⟩ := exists_finset_isUnramifiedAt K χ
  have hbad := eventually_cofinite.mp (hχ.and ht)
  let B := P ∪ (S ∪ hbad.toFinset)
  have hPB : P ⊆ B := Finset.subset_union_left
  obtain ⟨n, hn, hB⟩ := denominator hp B
  let m := p ^ (n + 1)
  have hmp : p ∣ m := dvd_pow_self _ (Nat.succ_ne_zero _)
  have hmn : n < m := Nat.lt_succ_self n |>.trans
    (Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left hp.two_le _))
  let g := fun k => asUnit (ratio (x : K) (y : K) m n k)
  let A := fun v k => χ.infiniteComponent v (infiniteIdeleProjection K v (diagonalUnits K (g k)))
  let C := fun v k => χ.finiteComponent v (finiteIdeleProjection K v (diagonalUnits K (g k)))
  have hprod (k : ℕ) : (∏ v, A v k) * (∏ v ∈ B, C v k) = 1 := by
    apply fixed_product χ (g k) B
    intro v hv
    simp only [B, Finset.mem_union, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
      not_not] at hv
    exact outside χ x y hp v ((hP v).not.mp hv.1) (hS v hv.2.1) hv.2.2.1 hv.2.2.2 (n+1) n k
  let c := fun v => if residueCharacteristic v = p then
      χ.finiteComponent v (finiteIdeleProjection K v (diagonalUnits K a)) else 1
  have hA : Tendsto (fun k => ∏ v, A v k) atTop (𝓝 1) := by
    have h := tendsto_finsetProd (f := A) (a := fun _ => 1) Finset.univ
      (fun v _ => infinite_limit χ x y hmn v)
    simpa only [Finset.prod_const_one] using h
  have hC : Tendsto (fun k => ∏ v ∈ B, C v k) atTop (𝓝 (∏ v ∈ B, c v)) := by
    refine tendsto_finsetProd (f := C) (a := c) B fun v hv =>
      finite_limit χ a x y ?_ hx hmp hn v fun hv' => ⟨hB v hv hv', ?_⟩
    · exact_mod_cast hy
    · exact fun hd => hv' ((Nat.prime_dvd_prime_iff_eq (residueCharacteristic_prime v) hp).mp
        ((residueCharacteristic_prime v).dvd_of_dvd_pow hd))
  have hone : (∏ v ∈ B, c v) = 1 := by
    have H := hA.mul hC
    simp only [one_mul, hprod] at H
    exact tendsto_nhds_unique H tendsto_const_nhds
  rw [← Finset.prod_subset hPB (f := c) (fun v _ hv => ite_eq_right ((hP v).not.mp hv))] at hone
  exact (Finset.prod_congr rfl fun v hv => (ite_eq_left ((hP v).mp hv)).symm).trans hone

open IdeleDensity

private theorem local_vanish (χ : HeckeCharacter K)
    (hχ : ∀ᶠ v : FinitePlace K in cofinite, v.asIdeal.absNorm.Prime → χ.finiteComponent v = 1)
    (w : FinitePlace K) (b : (FiniteCompletion K w)ˣ) : χ.finiteComponent w b = 1 := by
  classical
  let P := (finite_setOf_residueCharacteristic_eq K (residueCharacteristic_prime w).ne_zero).toFinset
  have hP (v) : v ∈ P ↔ residueCharacteristic v = residueCharacteristic w :=
    Set.Finite.mem_toFinset _
  let F := fun q : LocalUnits (K := K) P => ∏ v : P, χ.finiteComponent v.val (q.2 v)
  have hF : Continuous F := by
    apply continuous_finsetProd
    exact fun v _ => (χ.finiteComponent v.val).continuous.comp
      ((continuous_apply v).comp continuous_snd)
  have hall (q : LocalUnits (K := K) P) : F q = 1 := by
    have hc : IsClosed {z | F z = 1} := isClosed_eq hF continuous_const
    refine hc.closure_subset_iff.mpr ?_ (denseRange_localDiagonal P q)
    rintro _ ⟨a, rfl⟩
    have h := product_over_prime χ hχ (residueCharacteristic_prime w) P hP a
    rw [← Finset.prod_coe_sort] at h
    exact h
  let i : P := ⟨w, (hP w).mpr rfl⟩
  have hs := hall (1, Pi.mulSingle i b)
  unfold F at hs
  rw [Finset.prod_eq_single i] at hs
  · simpa only [Pi.mulSingle_eq_same] using hs
  · intro j _ hj
    simp only [Pi.mulSingle_eq_of_ne hj, map_one]
  · simp

end DegreeOneHecke

/-- Restriction to almost all local groups at degree-one places detects a
continuous character of the idèle class group. -/
theorem degreeOneHecke : DegreeOneHeckeStatement.{u} := by
  intro K _ _ χ hχ
  let H := χ.onIdeles.toMonoidHom.ker
  have hH : IsClosed (H : Set (Ideles K)) :=
    isClosed_eq χ.onIdeles.continuous (continuous_const (y := (1 : ℂˣ)))
  have htop := IdeleDensity.eq_top_of_isClosed H ∅ hH χ.onIdeles_diagonalUnits
    (fun v _ b => DegreeOneHecke.local_vanish χ hχ v b)
  apply ContinuousMonoidHom.ext
  intro x
  refine Quotient.inductionOn x (fun a => ?_)
  have ha : a ∈ H := htop.symm ▸ Subgroup.mem_top _
  exact ha

end Langlands.Stabilization.Ordinary.Local
