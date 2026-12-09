import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumFactorization
import Mathlib.NumberTheory.GaussSum

/-! # Bounds for the rank-two restricted Gauss sum -/

noncomputable section

set_option autoImplicit false

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.HeckeFunctionalEquation
open Langlands.KTheory
open scoped NumberField

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussFactor

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Bound

variable {S : Finset (FinitePlace K)} {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

theorem norm_localSymbol_le (ε : rootsOfUnity n K →* ℂˣ) (c : R[S]) (hc : c ≠ 0)
    (v : FinitePlace K) (d : R[S]) : ‖localSymbol hζ ε c hc v d‖ ≤ 1 := by
  classical
  unfold localSymbol
  split_ifs with hd
  · rw [norm_one]
  · set r := WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v)
      (mapPlaceUnit (.inl v) (unitOf c hc)) (mapPlaceUnit (.inl v) (Units.mk0 (d : K) hd))
    have hr : r ^ n = 1 := Subtype.ext ((mem_rootsOfUnity n _).mp r.property)
    have h1 : ((ε r : ℂˣ) : ℂ) ^ n = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hr, map_one, Units.val_one]
    exact (Complex.norm_eq_one_of_pow_eq_one h1 (NeZero.ne n)).le

theorem norm_localTerm_le (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle)
    (X c : R[S]) (hc : c ≠ 0) (v : FinitePlace K) (d : R[S]) :
    ‖localTerm hζ ε ψ X c hc v d‖ ≤ 1 := by
  rw [localTerm, norm_mul, localPhase, Circle.norm_coe, mul_one]
  exact norm_localSymbol_le hζ ε c hc v d

theorem norm_localGaussSum_le_card (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X c : R[S]) (hc : c ≠ 0)
    (v : ↥(divisorPlaces S (unitOf c hc))) :
    ‖localGaussSum hζ ε ψ X c hc v‖ ≤ Nat.card (R[S] ⧸ divisorIdeal c hc v) := by
  classical
  have := finite_localQuotient c hc (not_mem_of_mem_divisorPlaces c hc v.2)
  let _ := Fintype.ofFinite (R[S] ⧸ divisorIdeal c hc v)
  unfold localGaussSum
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 fun y _ => norm_localTerm_le hζ ε ψ X c hc v.1 _).trans
    ?_
  rw [nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  exact_mod_cast (Finset.card_filter_le _ _).trans_eq Finset.card_univ

theorem eq_one_of_exp_neg_one_lt {a : WithZero (Multiplicative ℤ)} (h : WithZero.exp (-1) < a) (h1 : a ≤ 1) :
    a = 1 := by
  have ha : a ≠ 0 := (lt_of_le_of_lt zero_le h).ne'
  rw [← WithZero.exp_log ha] at h h1 ⊢
  rw [WithZero.exp_lt_exp] at h
  rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h1
  rw [show WithZero.log a = 0 by omega, WithZero.exp_zero]

omit [NeZero n] in
theorem valuation_eq_exp_neg_one (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S)
    (hk : localOrder c hc v = 1) : v.valuation K (c : K) = WithZero.exp (-1) := by
  rw [valuation_eq_exp_localOrder c hc hvS, hk, Nat.cast_one]

omit [NeZero n] in
/-- At a simple prime of `c` the local ideal is maximal. -/
theorem isMaximal_localIdeal (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S)
    (hk : localOrder c hc v = 1) : (localIdeal c v hvS).IsMaximal := by
  have hval := valuation_eq_exp_neg_one c hc hvS hk
  have hprime : (localIdeal c v hvS).IsPrime := by
    rw [Ideal.isPrime_iff]
    refine ⟨fun htop => ?_, fun {x y} hxy => ?_⟩
    · have h1 : (1 : R[S]) ∈ localIdeal c v hvS := htop ▸ Submodule.mem_top
      rw [mem_localIdeal, hval] at h1
      change v.valuation K 1 ≤ _ at h1
      rw [map_one, ← WithZero.exp_zero, WithZero.exp_le_exp] at h1
      omega
    · rw [mem_localIdeal, mem_localIdeal, hval]
      rw [mem_localIdeal, hval] at hxy
      change v.valuation K ((x : K) * (y : K)) ≤ _ at hxy
      rw [map_mul] at hxy
      by_contra h
      push Not at h
      obtain ⟨hx, hy⟩ := h
      rw [eq_one_of_exp_neg_one_lt hx (x.property v hvS), one_mul] at hxy
      exact absurd hxy (not_le.mpr hy)
  have := finite_localQuotient c hc hvS
  exact Ideal.Quotient.maximal_of_isField _ (Finite.isField_of_domain _)

omit [NeZero n] in
theorem localPhase_add (ψ : AddChar (Adeles K) Circle) (X c : R[S]) (v : FinitePlace K)
    (d e : R[S]) :
    localPhase ψ X c v (d + e) = localPhase ψ X c v d * localPhase ψ X c v e := by
  unfold localPhase
  have h : -((X : K) * ((d + e : R[S]) : K) / (c : K)) =
      -((X : K) * (d : K) / (c : K)) + -((X : K) * (e : K) / (c : K)) := by
    change -((X : K) * ((d : K) + (e : K)) / (c : K)) = _
    ring
  rw [h, map_add, map_add, AddChar.map_add_eq_mul, Circle.coe_mul]

omit [NeZero n] in
theorem localPhase_zero (ψ : AddChar (Adeles K) Circle) (X c : R[S]) (v : FinitePlace K) :
    localPhase ψ X c v 0 = 1 := by
  unfold localPhase
  have h : -((X : K) * ((0 : R[S]) : K) / (c : K)) = 0 := by
    change -((X : K) * 0 / (c : K)) = 0
    ring
  rw [h, map_zero, map_zero, AddChar.map_zero_eq_one, Circle.coe_one]

omit [NeZero n] in
/-- The local additive factor as an additive character of the residue ring. -/
def localAddChar {ψ : AddChar (Adeles K) Circle} (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S)
    (X c : R[S]) (hc : c ≠ 0) (v : ↥(divisorPlaces S (unitOf c hc))) :
    AddChar (R[S] ⧸ divisorIdeal c hc v) ℂ where
  toFun y := localPhase ψ X c v.1 (residueLift y)
  map_zero_eq_one' := by
    rw [localPhase_eq_of_sub_mem hψ X c (not_mem_of_mem_divisorPlaces c hc v.2) (e := 0)
      (by rw [sub_zero]; exact Ideal.Quotient.eq_zero_iff_mem.mp (mk_residueLift 0)),
      localPhase_zero]
  map_add_eq_mul' y y' := by
    rw [localPhase_eq_of_sub_mem hψ X c (not_mem_of_mem_divisorPlaces c hc v.2)
      (e := residueLift y + residueLift y') ?_, localPhase_add]
    rw [← Ideal.Quotient.eq, mk_residueLift, map_add, mk_residueLift, mk_residueLift]

theorem localSymbol_mul (ε : rootsOfUnity n K →* ℂˣ) (c : R[S]) (hc : c ≠ 0)
    (v : FinitePlace K) {d e : R[S]} (hd : (d : K) ≠ 0) (he : (e : K) ≠ 0) :
    localSymbol hζ ε c hc v (d * e) = localSymbol hζ ε c hc v d * localSymbol hζ ε c hc v e := by
  classical
  have hde : ((d * e : R[S]) : K) ≠ 0 := by
    change (d : K) * (e : K) ≠ 0
    exact mul_ne_zero hd he
  simp only [localSymbol, dite_eq_right hd, dite_eq_right he, dite_eq_right hde]
  have h : Units.mk0 ((d * e : R[S]) : K) hde = Units.mk0 (d : K) hd * Units.mk0 (e : K) he :=
    Units.ext rfl
  simp only [h, map_mul, Units.val_mul]

theorem localSymbol_ne_zero (ε : rootsOfUnity n K →* ℂˣ) (c : R[S]) (hc : c ≠ 0)
    (v : FinitePlace K) {d : R[S]} (hd : (d : K) ≠ 0) : localSymbol hζ ε c hc v d ≠ 0 := by
  classical
  simp only [localSymbol, dite_eq_right hd]
  exact Units.ne_zero _

theorem coe_ne_zero_of_valuation_eq_one {v : FinitePlace K} {d : R[S]}
    (hd : v.valuation K (d : K) = 1) : (d : K) ≠ 0 := fun h => by
  rw [h, map_zero] at hd
  exact zero_ne_one hd

theorem valuation_residueLift_eq_one (c : R[S]) (hc : c ≠ 0)
    (v : ↥(divisorPlaces S (unitOf c hc))) (y : (R[S] ⧸ divisorIdeal c hc v)ˣ) :
    v.1.valuation K (residueLift (y : R[S] ⧸ divisorIdeal c hc v) : K) = 1 :=
  valuation_eq_one_of_isUnit c hc v.2 (by rw [mk_residueLift]; exact y.isUnit)

/-- The local symbol factor as a character of the units of the residue ring. -/
def localUnitHom (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (c : R[S]) (hc : c ≠ 0)
    (v : ↥(divisorPlaces S (unitOf c hc))) : (R[S] ⧸ divisorIdeal c hc v)ˣ →* ℂˣ where
  toFun y := Units.mk0 (localSymbol hζ ε c hc v.1 (residueLift (y : R[S] ⧸ divisorIdeal c hc v)))
    (localSymbol_ne_zero hζ ε c hc v.1
      (coe_ne_zero_of_valuation_eq_one (valuation_residueLift_eq_one c hc v y)))
  map_one' := by
    classical
    ext
    rw [Units.val_mk0, Units.val_one, Units.val_one,
      localSymbol_eq_of_sub_mem hζ htame ε c hc v.2 (e := 1) (by
        change v.1.valuation K 1 = 1
        exact map_one _) (by
        rw [← Ideal.Quotient.eq, mk_residueLift, map_one])]
    have h1 : ((1 : R[S]) : K) ≠ 0 := one_ne_zero
    simp only [localSymbol, dite_eq_right h1]
    have h : Units.mk0 ((1 : R[S]) : K) h1 = 1 := Units.ext rfl
    rw [h, map_one, map_one, map_one, Units.val_one]
  map_mul' y y' := by
    ext
    have hy := valuation_residueLift_eq_one c hc v y
    have hy' := valuation_residueLift_eq_one c hc v y'
    simp only [Units.val_mk0, Units.val_mul]
    rw [← localSymbol_mul hζ ε c hc v.1 (coe_ne_zero_of_valuation_eq_one hy)
        (coe_ne_zero_of_valuation_eq_one hy')]
    refine localSymbol_eq_of_sub_mem hζ htame ε c hc v.2 ?_ ?_
    · change v.1.valuation K (_ * _) = 1
      rw [map_mul, hy, hy', mul_one]
    · rw [← Ideal.Quotient.eq, mk_residueLift, map_mul, mk_residueLift, mk_residueLift]

theorem exists_localPhase_ne_one {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) (hc : c ≠ 0)
    {v : FinitePlace K} (hvS : v ∉ S) (hk : localOrder c hc v = 1)
    (hX : v.valuation K (X : K) = 1) : ∃ d : R[S], localPhase ψ X c v d ≠ 1 := by
  classical
  have hvc := valuation_eq_exp_neg_one c hc hvS hk
  set x₀ : FiniteCompletion K v := algebraMap K (FiniteCompletion K v) (-((X : K) / (c : K)))
    with hx₀
  have hx₀v : Valued.v x₀ = WithZero.exp 1 := by
    have hval : Valued.v x₀ = v.valuation K (-((X : K) / (c : K))) :=
      valuedAdicCompletion_eq_valuation' v _
    rw [hval, Valuation.map_neg, map_div₀, hX, hvc, one_div, ← WithZero.exp_neg, neg_neg]
  have hnot : x₀ ∉ v.adicCompletionIntegers K := by
    rw [mem_adicCompletionIntegers, hx₀v, not_le, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  have hex := mt (hψ.2.2.2 v hvS x₀).mp hnot
  push Not at hex
  obtain ⟨y, hy⟩ := hex
  let a : ∀ w : FinitePlace K, FiniteCompletion K w :=
    Function.update (fun _ => 0) v (y : FiniteCompletion K v)
  have hav : a v = y := Function.update_self _ _ _
  have hy1 : Valued.v (y : FiniteCompletion K v) ≤ 1 := by
    have := y.property
    rwa [mem_adicCompletionIntegers] at this
  obtain ⟨x, hx⟩ := exists_integer_approx {v} a
    (fun w hw => by rw [Finset.mem_singleton.mp hw, hav]; exact hy1) (fun _ => -1)
    (fun _ _ => by norm_num)
  have hxv := hx v (Finset.mem_singleton_self v)
  rw [hav] at hxv
  refine ⟨algebraMap (𝓞 K) R[S] x, fun h => hy ?_⟩
  have hsplit : algebraMap K (FiniteCompletion K v)
      (-((X : K) * ((algebraMap (𝓞 K) R[S] x : R[S]) : K) / (c : K))) =
      x₀ * y + x₀ * (algebraMap K (FiniteCompletion K v) (algebraMap (𝓞 K) K x) - y) := by
    have hcoe : ((algebraMap (𝓞 K) R[S] x : R[S]) : K) = algebraMap (𝓞 K) K x := rfl
    rw [mul_sub, add_sub_cancel, hx₀, ← map_mul, hcoe]
    congr 1
    ring
  have htriv : ψ (finiteAdditiveInclusion K v
      (x₀ * (algebraMap K (FiniteCompletion K v) (algebraMap (𝓞 K) K x) - y))) = 1 := by
    have hmem : x₀ * (algebraMap K (FiniteCompletion K v) (algebraMap (𝓞 K) K x) - y) ∈
        v.adicCompletionIntegers K := by
      rw [mem_adicCompletionIntegers, Valuation.map_mul, hx₀v]
      calc WithZero.exp 1 * Valued.v
            (algebraMap K (FiniteCompletion K v) (algebraMap (𝓞 K) K x) - y)
          ≤ WithZero.exp 1 * WithZero.exp (-1) := by gcongr
        _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]
    simpa only [OneMemClass.coe_one, mul_one] using ((hψ.2.2.2 v hvS _).mpr hmem) 1
  have h' : ψ (finiteAdditiveInclusion K v (algebraMap K (FiniteCompletion K v)
      (-((X : K) * ((algebraMap (𝓞 K) R[S] x : R[S]) : K) / (c : K))))) = 1 :=
    Circle.coe_injective (by rw [Circle.coe_one]; exact h)
  rw [hsplit, map_add, AddChar.map_add_eq_mul, htriv, mul_one] at h'
  exact h'

/-- At a simple prime of `c` not dividing `X`, the local Gauss sum has absolute value at most
the square root of the order of the residue field. -/
theorem norm_localGaussSum_le_sqrt
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) (hc : c ≠ 0)
    (v : ↥(divisorPlaces S (unitOf c hc))) (hk : localOrder c hc v.1 = 1)
    (hX : v.1.valuation K (X : K) = 1) :
    ‖localGaussSum hζ ε ψ X c hc v‖ ≤ Real.sqrt (Nat.card (R[S] ⧸ divisorIdeal c hc v)) := by
  classical
  have hvS := not_mem_of_mem_divisorPlaces c hc v.2
  have hmax : (divisorIdeal c hc v).IsMaximal := isMaximal_localIdeal c hc hvS hk
  have := finite_localQuotient c hc hvS
  let _ : Fintype (R[S] ⧸ divisorIdeal c hc v) := Fintype.ofFinite _
  let _ : Field (R[S] ⧸ divisorIdeal c hc v) := Ideal.Quotient.field _
  let χ := MulChar.ofUnitHom (localUnitHom hζ htame ε c hc v)
  let ψ₀ := localAddChar hψ X c hc v
  have hG : localGaussSum hζ ε ψ X c hc v = gaussSum χ ψ₀ := by
    unfold localGaussSum gaussSum
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · obtain ⟨u, rfl⟩ := hy
      rw [MulChar.ofUnitHom_coe]
      rfl
    · rw [MulChar.map_nonunit χ hy, zero_mul]
  have hψ₀ : ψ₀ ≠ 1 := by
    intro h1
    obtain ⟨d, hd⟩ := exists_localPhase_ne_one hψ X c hc hvS hk hX
    apply hd
    have h2 := DFunLike.congr_fun h1 (Ideal.Quotient.mk (divisorIdeal c hc v) d)
    rw [AddChar.one_apply] at h2
    rw [← h2]
    exact (localPhase_eq_of_sub_mem hψ X c hvS
      (Ideal.Quotient.eq.mp (mk_residueLift (Ideal.Quotient.mk (divisorIdeal c hc v) d)))).symm
  rw [hG, Nat.card_eq_fintype_card]
  by_cases hχ : χ = 1
  · rw [hχ, gaussSum_one_left hψ₀, norm_neg, norm_one]
    exact Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  · have h := gaussSum_mul_gaussSum_eq_card hχ (AddChar.IsPrimitive.of_ne_one hψ₀)
    rw [← star_gaussSum_eq, ← starRingEnd_apply, Complex.mul_conj'] at h
    have hn : ‖gaussSum χ ψ₀‖ ^ 2 = (Fintype.card (R[S] ⧸ divisorIdeal c hc v) : ℝ) := by
      exact_mod_cast h
    rw [← hn, Real.sqrt_sq (norm_nonneg _)]

/-- The local bound for the restricted Gauss sum at a place `v` where `c` has order `k`. -/
def localBound (X : R[S]) (v : FinitePlace K) (k : ℕ) : ℝ :=
  if k = 1 ∧ v.valuation K (X : K) = 1 then Real.sqrt (Ideal.absNorm v.asIdeal)
  else (Ideal.absNorm v.asIdeal : ℝ) ^ k

theorem norm_kpRestrictedGaussSum_le
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) (hc : c ≠ 0) (T : Finset R[S])
    (hT : IsKPRestrictedGaussRepresentativeSet ψ S (X : K) c T) :
    ‖kpRestrictedGaussSum hζ ε ψ S (X : K) c hc T‖ ≤
      ∏ v ∈ divisorPlaces S (unitOf c hc), localBound X v (localOrder c hc v) := by
  rw [kpRestrictedGaussSum_eq_prod_localGaussSum hζ htame ε hψ X c hc T hT, norm_prod,
    ← Finset.prod_coe_sort (divisorPlaces S (unitOf c hc))]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun v _ => ?_
  have hvS := not_mem_of_mem_divisorPlaces c hc v.2
  have hcard := card_localQuotient_le c hc hvS
  unfold localBound
  split_ifs with h
  · refine (norm_localGaussSum_le_sqrt hζ htame ε hψ X c hc v h.1 h.2).trans ?_
    apply Real.sqrt_le_sqrt
    rw [h.1, pow_one] at hcard
    exact_mod_cast hcard
  · refine (norm_localGaussSum_le_card hζ ε ψ X c hc v).trans ?_
    exact_mod_cast hcard

end Bound

end Langlands.KazhdanPatterson.KPRankTwoGaussFactor
