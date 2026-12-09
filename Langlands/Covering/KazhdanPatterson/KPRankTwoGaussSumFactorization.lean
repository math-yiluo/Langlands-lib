import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussSumWellDefinedStatement
import Langlands.Global.Factors.HeckeProductFormula
import Langlands.Global.Hecke.AdelicLattice
import Langlands.Covering.KazhdanPatterson.KPNumberFieldAdelicComparison

/-! # Local factorization of the rank-two restricted Gauss sum -/

noncomputable section

set_option autoImplicit false

open Filter Topology IsDedekindDomain IsDedekindDomain.HeightOneSpectrum
open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.HeckeDivisor
open Langlands.Global.HeckeFunctionalEquation
open Langlands.KTheory Langlands.ClassFieldTheory.Local ValuativeRel
open Langlands.GaloisCohomology (unitsPow mem_unitsPow)
open GlobalClassFieldTheory.Reciprocity
open scoped NumberField nonZeroDivisors RestrictedProduct

universe u

namespace Langlands.KazhdanPatterson.KPRankTwoGaussFactor

variable {K : Type u} [Field K] [NumberField K]

local notation "R[" S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K

section Approximation

variable {S : Finset (FinitePlace K)}

theorem coe_ne_zero {c : R[S]} (hc : c ≠ 0) : (c : K) ≠ 0 := fun h => hc (Subtype.ext h)

/-- Strong approximation by algebraic integers at finitely many places, to levels at most
`0`, of local targets that are integral. -/
theorem exists_integer_approx (W : Finset (FinitePlace K))
    (a : ∀ v : FinitePlace K, FiniteCompletion K v) (ha : ∀ v ∈ W, Valued.v (a v) ≤ 1)
    (m : FinitePlace K → ℤ) (hm : ∀ v ∈ W, m v ≤ 0) :
    ∃ x : 𝓞 K, ∀ v ∈ W, Valued.v (algebraMap K (FiniteCompletion K v)
      (algebraMap (𝓞 K) K x) - a v) ≤ WithZero.exp (m v) := by
  obtain ⟨y, hy, hy'⟩ := Hecke.exists_approx W a m
  have hle : ∀ v : FinitePlace K, v.valuation K y ≤ 1 := by
    intro v
    have hval : Valued.v (algebraMap K (FiniteCompletion K v) y) = v.valuation K y :=
      valuedAdicCompletion_eq_valuation' v y
    rw [← hval]
    by_cases hv : v ∈ W
    · have h1 := (Hecke.mem_additiveLattice_iff_valued v _ (m v)).mp (hy v hv)
      have h2 : Valued.v (algebraMap K (FiniteCompletion K v) y) =
          Valued.v ((algebraMap K (FiniteCompletion K v) y - a v) + a v) := by
        rw [sub_add_cancel]
      rw [h2]
      refine (Valuation.map_add _ _ _).trans (max_le (h1.trans ?_) (ha v hv))
      rw [← WithZero.exp_zero, WithZero.exp_le_exp]
      exact hm v hv
    · simpa only [WithZero.exp_zero] using
        (Hecke.mem_additiveLattice_iff_valued v _ 0).mp (hy' v hv)
  obtain ⟨x, hx⟩ := mem_integers_of_valuation_le_one K y hle
  refine ⟨x, fun v hv => ?_⟩
  rw [hx]
  exact (Hecke.mem_additiveLattice_iff_valued v _ (m v)).mp (hy v hv)

theorem valued_algebraMap_le_one (a : R[S]) {v : FinitePlace K} (hv : v ∉ S) :
    Valued.v (algebraMap K (FiniteCompletion K v) (a : K)) ≤ 1 :=
  (valuedAdicCompletion_eq_valuation' (R := 𝓞 K) v (a : K)).trans_le (a.property v hv)

/-- Approximation of `S`-integers at finitely many places outside `S`. -/
theorem exists_sInteger_approx (W : Finset (FinitePlace K)) (hW : ∀ v ∈ W, v ∉ S)
    (a : FinitePlace K → R[S]) (m : FinitePlace K → ℤ) (hm : ∀ v ∈ W, m v ≤ 0) :
    ∃ x : R[S], ∀ v ∈ W, v.valuation K ((x : K) - (a v : K)) ≤ WithZero.exp (m v) := by
  obtain ⟨x, hx⟩ := exists_integer_approx W
    (fun v => algebraMap K (FiniteCompletion K v) (a v : K))
    (fun v hv => valued_algebraMap_le_one (a v) (hW v hv)) m hm
  refine ⟨algebraMap (𝓞 K) R[S] x, fun v hv => ?_⟩
  have hval : Valued.v (algebraMap K (FiniteCompletion K v) ((algebraMap (𝓞 K) R[S] x : K) -
      (a v : K))) = v.valuation K ((algebraMap (𝓞 K) R[S] x : K) - (a v : K)) :=
    valuedAdicCompletion_eq_valuation' v _
  rw [← hval, map_sub]
  exact hx v hv

end Approximation

section Ideals

variable {S : Finset (FinitePlace K)}

/-- The finite places outside `S` at which `c` has positive order. -/
def divisorPlaces (S : Finset (FinitePlace K)) (c : Kˣ) : Finset (FinitePlace K) := by
  classical
  exact (principalDivisor c).support.filter (fun v => v ∉ S ∧ 0 < principalDivisor c v)

theorem mem_divisorPlaces {c : Kˣ} {v : FinitePlace K} :
    v ∈ divisorPlaces S c ↔ v ∉ S ∧ v.valuation K (c : K) < 1 := by
  classical
  rw [divisorPlaces, Finset.mem_filter, Finsupp.mem_support_iff,
    Hecke.valuation_eq_exp_neg_count v c.ne_zero, ← principalDivisor_apply,
    WithZero.exp_lt_one_iff, neg_lt_zero]
  exact ⟨And.right, fun h => ⟨ne_of_gt h.2, h⟩⟩

/-- The ideal of `S`-integers whose `v`-adic valuation is at most that of `c`. -/
def localIdeal (c : R[S]) (v : FinitePlace K) (hv : v ∉ S) : Ideal R[S] where
  carrier := {x | v.valuation K (x : K) ≤ v.valuation K (c : K)}
  add_mem' {x y} hx hy := by
    change v.valuation K ((x : K) + (y : K)) ≤ _
    exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  zero_mem' := by
    change v.valuation K 0 ≤ _
    simp
  smul_mem' a x hx := by
    change v.valuation K ((a : K) * (x : K)) ≤ _
    rw [map_mul]
    exact (mul_le_of_le_one_left' (a.property v hv)).trans hx

theorem mem_localIdeal {c : R[S]} {v : FinitePlace K} {hv : v ∉ S} {x : R[S]} :
    x ∈ localIdeal c v hv ↔ v.valuation K (x : K) ≤ v.valuation K (c : K) := Iff.rfl

theorem valuation_le_one_of_mem_integer (x : R[S]) {v : FinitePlace K} (hv : v ∉ S) :
    v.valuation K (x : K) ≤ 1 := x.property v hv

/-- The modulus as a field unit. -/
def unitOf (c : R[S]) (hc : c ≠ 0) : Kˣ := Units.mk0 (c : K) (coe_ne_zero hc)

theorem not_mem_of_mem_divisorPlaces (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K}
    (hv : v ∈ divisorPlaces S (unitOf c hc)) : v ∉ S :=
  (mem_divisorPlaces.mp hv).1

/-- The local ideals at the places of the divisor of `c`. -/
abbrev divisorIdeal (c : R[S]) (hc : c ≠ 0) (v : ↥(divisorPlaces S (unitOf c hc))) : Ideal R[S] :=
  localIdeal c v.1 (not_mem_of_mem_divisorPlaces c hc v.2)

theorem iInf_divisorIdeal (c : R[S]) (hc : c ≠ 0) : (⨅ v, divisorIdeal c hc v) = Ideal.span {c} := by
  apply le_antisymm
  · intro x hx
    rw [Ideal.mem_iInf] at hx
    rw [Ideal.mem_span_singleton']
    have hc0 := coe_ne_zero hc
    refine ⟨⟨(x : K) / (c : K), fun w hw => ?_⟩, Subtype.ext ?_⟩
    · have hcw : w.valuation K (c : K) ≠ 0 := (map_ne_zero _).mpr hc0
      by_cases hwD : w.valuation K (c : K) < 1
      · have h := hx ⟨w, mem_divisorPlaces.mpr ⟨hw, hwD⟩⟩
        change w.valuation K (x : K) ≤ w.valuation K (c : K) at h
        change w.valuation K ((x : K) / (c : K)) ≤ 1
        rw [map_div₀]
        exact div_le_one_of_le₀ h zero_le
      · have hc1 : w.valuation K (c : K) = 1 :=
          le_antisymm (c.property w hw) (not_lt.mp hwD)
        change w.valuation K ((x : K) / (c : K)) ≤ 1
        rw [map_div₀, hc1, div_one]
        exact x.property w hw
    · change (x : K) / (c : K) * (c : K) = (x : K)
      exact div_mul_cancel₀ _ hc0
  · rw [Ideal.span_le]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [SetLike.mem_coe, Ideal.mem_iInf]
    intro v
    exact mem_localIdeal.mpr le_rfl

theorem isCoprime_divisorIdeal (c : R[S]) (hc : c ≠ 0) :
    Pairwise fun v w => IsCoprime (divisorIdeal c hc v) (divisorIdeal c hc w) := by
  classical
  intro v w hvw
  have hvw' : v.1 ≠ w.1 := fun h => hvw (Subtype.ext h)
  have hc0 := coe_ne_zero hc
  have hvS := not_mem_of_mem_divisorPlaces c hc v.2
  have hwS := not_mem_of_mem_divisorPlaces c hc w.2
  have hv1 := (mem_divisorPlaces.mp v.2).2
  have hw1 := (mem_divisorPlaces.mp w.2).2
  let m : FinitePlace K → ℤ := fun u => WithZero.log (u.valuation K (c : K))
  have hm : ∀ u ∈ ({v.1, w.1} : Finset (FinitePlace K)), m u ≤ 0 := by
    intro u hu
    have hu' : u ∉ S := by
      rcases Finset.mem_insert.mp hu with h | h
      · exact h ▸ hvS
      · exact (Finset.mem_singleton.mp h) ▸ hwS
    have h0 : u.valuation K (c : K) ≠ 0 := (map_ne_zero _).mpr hc0
    have := c.property u hu'
    rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
    exact this
  have hexp : ∀ u : FinitePlace K, WithZero.exp (m u) = u.valuation K (c : K) := fun u =>
    WithZero.exp_log ((map_ne_zero _).mpr hc0)
  obtain ⟨x, hx⟩ := exists_sInteger_approx (S := S) {v.1, w.1}
    (fun u hu => by
      rcases Finset.mem_insert.mp hu with h | h
      · exact h ▸ hvS
      · exact (Finset.mem_singleton.mp h) ▸ hwS)
    (fun u => if u = v.1 then 0 else 1) m hm
  have hxv := hx v.1 (Finset.mem_insert_self _ _)
  have hxw := hx w.1 (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
  rw [ite_eq_left (rfl : v.1 = v.1), hexp] at hxv
  rw [ite_eq_right (Ne.symm hvw'), hexp] at hxw
  rw [Ideal.isCoprime_iff_exists]
  refine ⟨x, ?_, 1 - x, ?_, add_sub_cancel x 1⟩
  · change v.1.valuation K (x : K) ≤ v.1.valuation K (c : K)
    simpa using hxv
  · change w.1.valuation K ((1 : K) - (x : K)) ≤ w.1.valuation K (c : K)
    rw [← Valuation.map_neg, neg_sub]
    simpa using hxw

end Ideals


section Residues

variable {S : Finset (FinitePlace K)}

theorem algebraMap_mem_adicCompletionIntegers {v : FinitePlace K} {z : K}
    (hz : v.valuation K z ≤ 1) :
    algebraMap K (FiniteCompletion K v) z ∈ v.adicCompletionIntegers K := by
  rw [mem_adicCompletionIntegers]
  exact (valuedAdicCompletion_eq_valuation' (K := K) v z).trans_le hz

theorem valuation_eq_exp_principalDivisor (c : R[S]) (hc : c ≠ 0) (v : FinitePlace K) :
    v.valuation K (c : K) = WithZero.exp (-principalDivisor (unitOf c hc) v) := by
  rw [Hecke.valuation_eq_exp_neg_count v (coe_ne_zero hc), principalDivisor_apply]
  rfl

theorem valuation_eq_one_of_not_mem (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S)
    (hvD : v ∉ divisorPlaces S (unitOf c hc)) : v.valuation K (c : K) = 1 :=
  le_antisymm (c.property v hvS) (not_lt.mp fun h => hvD (mem_divisorPlaces.mpr ⟨hvS, h⟩))

/-- The order of `c` at a finite place. -/
abbrev localOrder (c : R[S]) (hc : c ≠ 0) (v : FinitePlace K) : ℕ :=
  (principalDivisor (unitOf c hc) v).toNat

theorem principalDivisor_nonneg (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S) :
    0 ≤ principalDivisor (unitOf c hc) v := by
  have h := c.property v hvS
  rw [valuation_eq_exp_principalDivisor c hc, ← WithZero.exp_zero, WithZero.exp_le_exp] at h
  omega

theorem valuation_eq_exp_localOrder (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S) :
    v.valuation K (c : K) = WithZero.exp (-(localOrder c hc v : ℤ)) := by
  rw [valuation_eq_exp_principalDivisor c hc,
    Int.toNat_of_nonneg (principalDivisor_nonneg c hc hvS)]

theorem exists_integer_sub_mem (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S)
    (a : R[S]) : ∃ x : 𝓞 K, a - algebraMap (𝓞 K) R[S] x ∈ localIdeal c v hvS := by
  have hc0 : v.valuation K (c : K) ≠ 0 := (map_ne_zero _).mpr (coe_ne_zero hc)
  obtain ⟨x, hx⟩ := exists_integer_approx {v}
    (fun w => algebraMap K (FiniteCompletion K w) (a : K))
    (fun w hw => by
      rw [Finset.mem_singleton.mp hw]
      exact valued_algebraMap_le_one a hvS)
    (fun _ => WithZero.log (v.valuation K (c : K)))
    (fun w _ => by
      have := c.property v hvS
      rw [← WithZero.exp_log hc0, ← WithZero.exp_zero, WithZero.exp_le_exp] at this
      exact this)
  have h := hx v (Finset.mem_singleton_self v)
  rw [← map_sub, WithZero.exp_log hc0] at h
  have hval : Valued.v (algebraMap K (FiniteCompletion K v) (algebraMap (𝓞 K) K x - (a : K))) =
      v.valuation K (algebraMap (𝓞 K) K x - (a : K)) := valuedAdicCompletion_eq_valuation' v _
  rw [hval] at h
  refine ⟨x, ?_⟩
  rw [mem_localIdeal]
  change v.valuation K ((a : K) - algebraMap (𝓞 K) K x) ≤ _
  rw [Valuation.map_sub_swap]
  exact h

theorem pow_le_comap_localIdeal (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S) :
    v.asIdeal ^ localOrder c hc v ≤ (localIdeal c v hvS).comap (algebraMap (𝓞 K) R[S]) := by
  intro x hx
  rw [Ideal.mem_comap, mem_localIdeal, valuation_eq_exp_localOrder c hc hvS]
  change v.valuation K (algebraMap (𝓞 K) K x) ≤ _
  rw [valuation_of_algebraMap]
  exact (intValuation_le_pow_iff_mem v x _).mpr hx

/-- Reduction from algebraic integers modulo `𝔭ᵥ ^ k` onto `R[S]` modulo the local ideal. -/
def integerQuotientMap (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S) :
    𝓞 K ⧸ v.asIdeal ^ localOrder c hc v →+* R[S] ⧸ localIdeal c v hvS :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk _).comp (algebraMap (𝓞 K) R[S])) fun _ hx =>
    Ideal.Quotient.eq_zero_iff_mem.mpr (pow_le_comap_localIdeal c hc hvS hx)

theorem integerQuotientMap_surjective (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K}
    (hvS : v ∉ S) : Function.Surjective (integerQuotientMap c hc hvS) := by
  intro y
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨x, hx⟩ := exists_integer_sub_mem c hc hvS a
  refine ⟨Ideal.Quotient.mk _ x, ?_⟩
  rw [integerQuotientMap, Ideal.Quotient.lift_mk, RingHom.comp_apply]
  exact (Ideal.Quotient.eq.mpr hx).symm

theorem finite_integerQuotient (v : FinitePlace K) (k : ℕ) : Finite (𝓞 K ⧸ v.asIdeal ^ k) := by
  rw [← Ideal.absNorm_ne_zero_iff, Ne, Ideal.absNorm_eq_zero_iff]
  exact pow_ne_zero _ v.ne_bot

theorem finite_localQuotient (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S) :
    Finite (R[S] ⧸ localIdeal c v hvS) := by
  have := finite_integerQuotient v (localOrder c hc v)
  exact Finite.of_surjective _ (integerQuotientMap_surjective c hc hvS)

theorem card_localQuotient_le (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K} (hvS : v ∉ S) :
    Nat.card (R[S] ⧸ localIdeal c v hvS) ≤ Ideal.absNorm v.asIdeal ^ localOrder c hc v := by
  have := finite_integerQuotient v (localOrder c hc v)
  rw [← map_pow, Ideal.absNorm_apply, Submodule.cardQuot_apply]
  exact Nat.card_le_card_of_surjective _ (integerQuotientMap_surjective c hc hvS)

/-- A chosen lift of a residue class. -/
def residueLift {I : Ideal R[S]} (y : R[S] ⧸ I) : R[S] :=
  (Ideal.Quotient.mk_surjective y).choose

theorem mk_residueLift {I : Ideal R[S]} (y : R[S] ⧸ I) :
    Ideal.Quotient.mk I (residueLift y) = y :=
  (Ideal.Quotient.mk_surjective y).choose_spec

theorem span_le_divisorIdeal (c : R[S]) (hc : c ≠ 0) (v : ↥(divisorPlaces S (unitOf c hc))) :
    Ideal.span {c} ≤ divisorIdeal c hc v :=
  iInf_divisorIdeal c hc ▸ iInf_le (fun w => divisorIdeal c hc w) v

end Residues

section Additive

variable {S : Finset (FinitePlace K)}

theorem additive_eq_one_of_valuation_le_one {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) {v : FinitePlace K} (hv : v ∉ S) {z : K}
    (hz : v.valuation K z ≤ 1) :
    ψ (finiteAdditiveInclusion K v (algebraMap K (FiniteCompletion K v) z)) = 1 := by
  simpa only [OneMemClass.coe_one, mul_one] using
    ((hψ.2.2.2 v hv _).mpr (algebraMap_mem_adicCompletionIntegers hz)) 1

/-- The local additive factor `ψᵥ(-X d / c)` at a finite place. -/
def localPhase (ψ : AddChar (Adeles K) Circle) (X c : R[S]) (v : FinitePlace K) (d : R[S]) :
    ℂ :=
  (ψ (finiteAdditiveInclusion K v
    (algebraMap K (FiniteCompletion K v) (-((X : K) * (d : K) / (c : K))))) : ℂ)

theorem valuation_mul_div_le_one_of_not_mem (X c : R[S]) (hc : c ≠ 0) {v : FinitePlace K}
    (hvS : v ∉ S) (hvD : v ∉ divisorPlaces S (unitOf c hc)) (d : R[S]) :
    v.valuation K ((X : K) * (d : K) / (c : K)) ≤ 1 := by
  rw [map_div₀, valuation_eq_one_of_not_mem c hc hvS hvD, div_one, map_mul]
  exact mul_le_one' (X.property v hvS) (d.property v hvS)

/-- The archimedean additive phase of a term of the Gauss sum is the product of the local
additive factors at the places of the divisor of `c`. -/
theorem archimedeanPhase_eq_prod {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) (hc : c ≠ 0) (d : R[S])
    (hd : ∀ v ∈ S, ψ (finiteAdditiveInclusion K v
      (algebraMap K (FiniteCompletion K v) ((X : K) * (d : K) / (c : K)))) = 1) :
    ∏ v : InfinitePlace K, (ψ (infiniteAdditiveInclusion K v
        (algebraMap K (InfiniteCompletion K v) ((X : K) * (d : K) / (c : K)))) : ℂ) =
      ∏ v ∈ divisorPlaces S (unitOf c hc), localPhase ψ X c v d := by
  classical
  let x : K := (X : K) * (d : K) / (c : K)
  let θ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles K) :=
    ⟨ψ, hψ.1, fun h => by
      obtain ⟨y, hy⟩ := hψ.2.2.1
      exact hy (DFunLike.congr_fun h y)⟩
  let D := divisorPlaces S (unitOf c hc)
  let W := S ∪ D ∪ additiveIntegralControl θ
  have hW : nonintegralPlaces (diagonal K x).2 ⊆ W := by
    intro v hv
    by_contra hv'
    have hvS : v ∉ S := fun h => hv' (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hvD : v ∉ D := fun h => hv' (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hmem : algebraMap K (FiniteCompletion K v) x ∈ v.adicCompletionIntegers K :=
      algebraMap_mem_adicCompletionIntegers
        (valuation_mul_div_le_one_of_not_mem X c hc hvS hvD d)
    change v ∈ (Filter.eventually_cofinite.mp (diagonal K x).2.2).toFinset at hv
    rw [Set.Finite.mem_toFinset] at hv
    exact hv hmem
  have hp := diagonal_additive_product θ hψ.2.1 x W Finset.subset_union_right hW
  have hDW : D ⊆ W := fun v hv => Finset.mem_union_left _ (Finset.mem_union_right _ hv)
  have hsub : (∏ v ∈ W, finiteAdditiveRestriction θ v (algebraMap K (FiniteCompletion K v) x)) =
      ∏ v ∈ D, ψ (finiteAdditiveInclusion K v (algebraMap K (FiniteCompletion K v) x)) := by
    refine (Finset.prod_subset hDW fun v _ hvD => ?_).symm
    change ψ (finiteAdditiveInclusion K v (algebraMap K (FiniteCompletion K v) x)) = 1
    by_cases hvS : v ∈ S
    · exact hd v hvS
    · exact additive_eq_one_of_valuation_le_one hψ hvS
        (valuation_mul_div_le_one_of_not_mem X c hc hvS hvD d)
  rw [hsub] at hp
  change (∏ v : InfinitePlace K,
    ψ (infiniteAdditiveInclusion K v (algebraMap K (InfiniteCompletion K v) x))) * _ = 1 at hp
  have key : (∏ v : InfinitePlace K,
      ψ (infiniteAdditiveInclusion K v (algebraMap K (InfiniteCompletion K v) x))) =
      ∏ v ∈ D, ψ (finiteAdditiveInclusion K v (algebraMap K (FiniteCompletion K v) (-x))) := by
    rw [eq_inv_of_mul_eq_one_left hp, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_neg, map_neg, AddChar.map_neg_eq_inv]
  have := congrArg Circle.coeHom key
  rw [map_prod, map_prod] at this
  exact this

theorem localPhase_eq_of_sub_mem {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) {v : FinitePlace K}
    (hvS : v ∉ S) {d e : R[S]} (hde : d - e ∈ localIdeal c v hvS) :
    localPhase ψ X c v d = localPhase ψ X c v e := by
  have hsplit : -((X : K) * (d : K) / (c : K)) =
      -((X : K) * (e : K) / (c : K)) + -((X : K) * ((d - e : R[S]) : K) / (c : K)) := by
    change _ = _ + -((X : K) * ((d : K) - (e : K)) / (c : K))
    ring
  have htriv : ψ (finiteAdditiveInclusion K v (algebraMap K (FiniteCompletion K v)
      (-((X : K) * ((d - e : R[S]) : K) / (c : K))))) = 1 := by
    refine additive_eq_one_of_valuation_le_one hψ hvS ?_
    rw [Valuation.map_neg, map_div₀, map_mul]
    exact div_le_one_of_le₀ ((mul_le_of_le_one_left' (X.property v hvS)).trans hde) zero_le
  unfold localPhase
  rw [hsplit, map_add, map_add, AddChar.map_add_eq_mul, htriv, mul_one]

end Additive

section Symbol

variable {S : Finset (FinitePlace K)} {n : ℕ} [NeZero n] (hζ : (primitiveRoots n K).Nonempty)

local notation "P" => WeilHilbertSymbol.kpNumberFieldPlacePairing hζ

/-- Field units mapped into the completion at a place. -/
def mapPlaceUnit (v : NumberFieldPlace K) : Kˣ →* (placeCompletion K v)ˣ :=
  Units.map (algebraMap K (placeCompletion K v)).toMonoidHom

attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

theorem placePairing_principalUnit_right (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) (a b : Kˣ)
    (hb : v.valuation K ((b : K) - 1) < 1) :
    P (.inl v) (mapPlaceUnit (.inl v) a) (mapPlaceUnit (.inl v) b) = 1 := by
  let F := (NumberField.HeightOneSpectrum.adicAbv K v).Completion
  let x : Fˣ := mapPlaceUnit (.inl v) b
  let y : Fˣ := mapPlaceUnit (.inl v) a
  have hx : discreteLocalValuation F ((x : F) - 1) < 1 := by
    rw [← (discreteLocalValuation F).vlt_one_iff]
    change ¬ (1 : F) ≤ᵥ (x : F) - 1
    rw [finitePlaceCompletion_vle_iff v, norm_one, not_le]
    change ‖algebraMap K F (b : K) - 1‖ < 1
    rw [← map_one (algebraMap K F), ← map_sub, norm_algebraMap_finitePlaceCompletion,
      NumberField.HeightOneSpectrum.adicAbv_def]
    exact_mod_cast (WithZeroMulInt.toNNReal_lt_one_iff
      (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).mpr hb
  rw [WeilHilbertSymbol.kpNumberFieldPlacePairing_apply]
  change finitePlaceSteinbergSymbol v hζ x y = 1
  let ζv := primitiveRoots_finitePlaceCompletion_nonempty hζ v
  rw [show finitePlaceSteinbergSymbol v hζ x y =
      (rootsOfUnityEquivOfRingHom (algebraMap K F) hζ).symm
        (hilbertNormResidue ζv x y) from rfl,
    hilbertNormResidue_tame (natCast_residue_finitePlaceCompletion_ne_zero v hv) ζv x y,
    tameSymbol_principalUnit_left (discreteLocalValuation F) x y hx,
    map_one, inv_one, map_one, map_one]

/-- The local symbol factor `ε((c, d)ᵥ)` at a finite place. -/
def localSymbol (ε : rootsOfUnity n K →* ℂˣ) (c : R[S]) (hc : c ≠ 0) (v : FinitePlace K)
    (d : R[S]) : ℂ := by
  classical
  exact if hd : (d : K) = 0 then 1 else
    ((ε (P (.inl v) (mapPlaceUnit (.inl v) (unitOf c hc))
      (mapPlaceUnit (.inl v) (Units.mk0 (d : K) hd))) : ℂˣ) : ℂ)

/-- The factor of a Gauss sum term at a place of the divisor of `c`. -/
def localTerm (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle) (X c : R[S])
    (hc : c ≠ 0) (v : FinitePlace K) (d : R[S]) : ℂ :=
  localSymbol hζ ε c hc v d * localPhase ψ X c v d

/-- The term of the restricted Gauss sum at `d`. -/
def gaussSummand (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle) (X c : R[S])
    (hc : c ≠ 0) (d : R[S]) : ℂ := by
  classical
  exact (if hd : (d : K) = 0 then 1
      else ((ε (kpRestrictedLegendreSymbol hζ S (unitOf c hc) (Units.mk0 (d : K) hd)) : ℂˣ) :
        ℂ)) *
    ∏ v : InfinitePlace K,
      (ψ (infiniteAdditiveInclusion K v
        (algebraMap K (InfiniteCompletion K v) ((X : K) * (d : K) / (c : K)))) : ℂ)

theorem kpRestrictedGaussSum_eq_sum (ε : rootsOfUnity n K →* ℂˣ)
    (ψ : AddChar (Adeles K) Circle) (X c : R[S]) (hc : c ≠ 0) (T : Finset R[S]) :
    kpRestrictedGaussSum hζ ε ψ S (X : K) c hc T = ∑ d ∈ T, gaussSummand hζ ε ψ X c hc d :=
  rfl

theorem gaussSummand_eq_prod (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) (hc : c ≠ 0) (d : R[S])
    (hd : ∀ v ∈ S, ψ (finiteAdditiveInclusion K v
      (algebraMap K (FiniteCompletion K v) ((X : K) * (d : K) / (c : K)))) = 1) :
    gaussSummand hζ ε ψ X c hc d =
      ∏ v ∈ divisorPlaces S (unitOf c hc), localTerm hζ ε ψ X c hc v d := by
  classical
  simp only [localTerm, Finset.prod_mul_distrib]
  rw [← archimedeanPhase_eq_prod hψ X c hc d hd]
  unfold gaussSummand
  congr 1
  by_cases h0 : (d : K) = 0
  · rw [dite_eq_left h0]
    exact (Finset.prod_eq_one fun v _ => by simp only [localSymbol, dite_eq_left h0]).symm
  · rw [dite_eq_right h0]
    simp only [localSymbol, dite_eq_right h0]
    rw [← Units.coe_prod, ← map_prod]
    rfl

theorem valuation_eq_one_of_isUnit (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K}
    (hv : v ∈ divisorPlaces S (unitOf c hc)) {e : R[S]}
    (he : IsUnit (Ideal.Quotient.mk (localIdeal c v (not_mem_of_mem_divisorPlaces c hc hv)) e)) :
    v.valuation K (e : K) = 1 := by
  obtain ⟨hvS, hvc⟩ := mem_divisorPlaces.mp hv
  obtain ⟨b, hb⟩ := he.exists_right_inv
  obtain ⟨b', rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hb
  have hlt : v.valuation K ((e : K) * (b' : K) - 1) < 1 :=
    (show v.valuation K ((e * b' - 1 : R[S]) : K) ≤ v.valuation K (c : K) from hb).trans_lt hvc
  have hprod : v.valuation K ((e : K) * (b' : K)) = 1 := by
    have := (v.valuation K).map_eq_of_sub_lt (x := 1) (y := (e : K) * (b' : K))
      (by rw [map_one]; exact hlt)
    rw [this, map_one]
  rw [map_mul] at hprod
  exact eq_one_of_one_le_mul_left (e.property v hvS) (b'.property v hvS) hprod.ge

theorem localSymbol_eq_of_sub_mem
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) (c : R[S]) (hc : c ≠ 0) {v : FinitePlace K}
    (hv : v ∈ divisorPlaces S (unitOf c hc)) {d e : R[S]} (he : v.valuation K (e : K) = 1)
    (hde : d - e ∈ localIdeal c v (not_mem_of_mem_divisorPlaces c hc hv)) :
    localSymbol hζ ε c hc v d = localSymbol hζ ε c hc v e := by
  classical
  obtain ⟨hvS, hvc⟩ := mem_divisorPlaces.mp hv
  have hlt : v.valuation K ((d : K) - (e : K)) < 1 :=
    (show v.valuation K ((d - e : R[S]) : K) ≤ v.valuation K (c : K) from hde).trans_lt hvc
  have hd1 : v.valuation K (d : K) = 1 := by
    have := (v.valuation K).map_eq_of_sub_lt (x := (e : K)) (y := (d : K))
      (by rw [he]; exact hlt)
    rw [this, he]
  have hd0 : (d : K) ≠ 0 := fun h => by rw [h, map_zero] at hd1; exact zero_ne_one hd1
  have he0 : (e : K) ≠ 0 := fun h => by rw [h, map_zero] at he; exact zero_ne_one he
  have hquot : v.valuation K
      (((Units.mk0 (d : K) hd0 / Units.mk0 (e : K) he0 : Kˣ) : K) - 1) < 1 := by
    rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, div_sub_one he0, map_div₀, he,
      div_one]
    exact hlt
  have hp := placePairing_principalUnit_right hζ v (htame v hvS) (unitOf c hc)
    (Units.mk0 (d : K) hd0 / Units.mk0 (e : K) he0) hquot
  rw [map_div, map_div] at hp
  simp only [localSymbol, dite_eq_right hd0, dite_eq_right he0]
  rw [div_eq_one.mp hp]

theorem localTerm_eq_of_sub_mem
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) (hc : c ≠ 0) {v : FinitePlace K}
    (hv : v ∈ divisorPlaces S (unitOf c hc)) {d e : R[S]} (he : v.valuation K (e : K) = 1)
    (hde : d - e ∈ localIdeal c v (not_mem_of_mem_divisorPlaces c hc hv)) :
    localTerm hζ ε ψ X c hc v d = localTerm hζ ε ψ X c hc v e := by
  rw [localTerm, localTerm, localSymbol_eq_of_sub_mem hζ htame ε c hc hv he hde,
    localPhase_eq_of_sub_mem hψ X c _ hde]

/-- The local Gauss sum at a place of the divisor of `c`: the sum of the local factors over
the units of `R[S]` modulo the local ideal. -/
def localGaussSum (ε : rootsOfUnity n K →* ℂˣ) (ψ : AddChar (Adeles K) Circle) (X c : R[S])
    (hc : c ≠ 0) (v : ↥(divisorPlaces S (unitOf c hc))) : ℂ := by
  classical
  have := finite_localQuotient c hc (not_mem_of_mem_divisorPlaces c hc v.2)
  letI := Fintype.ofFinite (R[S] ⧸ divisorIdeal c hc v)
  exact ∑ y ∈ Finset.univ.filter (fun y : R[S] ⧸ divisorIdeal c hc v => IsUnit y),
    localTerm hζ ε ψ X c hc v.1 (residueLift y)

/-- Factorization of the restricted Gauss sum into local Gauss sums at the places of the
divisor of `c`. -/
theorem kpRestrictedGaussSum_eq_prod_localGaussSum
    (htame : ∀ v ∉ S, Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n)
    (ε : rootsOfUnity n K →* ℂˣ) {ψ : AddChar (Adeles K) Circle}
    (hψ : IsKPRankTwoGaussAdditiveCharacter ψ S) (X c : R[S]) (hc : c ≠ 0) (T : Finset R[S])
    (hT : IsKPRestrictedGaussRepresentativeSet ψ S (X : K) c T) :
    kpRestrictedGaussSum hζ ε ψ S (X : K) c hc T = ∏ v, localGaussSum hζ ε ψ X c hc v := by
  classical
  let D := divisorPlaces S (unitOf c hc)
  let I : ↥D → Ideal R[S] := fun v => divisorIdeal c hc v
  have hfin (v : ↥D) : Finite (R[S] ⧸ I v) :=
    finite_localQuotient c hc (not_mem_of_mem_divisorPlaces c hc v.2)
  let _ (v : ↥D) : Fintype (R[S] ⧸ I v) := Fintype.ofFinite _
  let U : (v : ↥D) → Finset (R[S] ⧸ I v) := fun v => Finset.univ.filter IsUnit
  let H : (v : ↥D) → R[S] ⧸ I v → ℂ := fun v y => localTerm hζ ε ψ X c hc v.1 (residueLift y)
  have hloc : ∀ v, localGaussSum hζ ε ψ X c hc v = ∑ y ∈ U v, H v y := fun v => rfl
  simp only [hloc]
  rw [Finset.prod_univ_sum, kpRestrictedGaussSum_eq_sum]
  have hunit (d : R[S]) (hd : d ∈ T) (v : ↥D) : IsUnit (Ideal.Quotient.mk (I v) d) := by
    have := (hT.1.mapsTo hd).map (Ideal.Quotient.factor (span_le_divisorIdeal c hc v))
    rwa [Ideal.Quotient.factor_mk] at this
  refine Finset.sum_nbij (fun d v => Ideal.Quotient.mk (I v) d) ?_ ?_ ?_ ?_
  · intro d hd
    rw [Fintype.mem_piFinset]
    intro v
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunit d hd v⟩
  · intro d hd d' hd' h
    apply hT.1.injOn hd hd'
    rw [Ideal.Quotient.eq, ← iInf_divisorIdeal c hc, Ideal.mem_iInf]
    intro v
    exact Ideal.Quotient.eq.mp (congrFun h v)
  · intro x hx
    rw [Finset.mem_coe, Fintype.mem_piFinset] at hx
    let Φ := (Ideal.quotEquivOfEq (iInf_divisorIdeal c hc).symm).trans
      (Ideal.quotientInfRingEquivPiQuotient _ (isCoprime_divisorIdeal c hc))
    have hxu : IsUnit (Φ.symm x) :=
      (Pi.isUnit_iff.mpr fun v => (Finset.mem_filter.mp (hx v)).2).map Φ.symm
    obtain ⟨d, hd, hdx⟩ := hT.1.surjOn hxu
    refine ⟨d, hd, ?_⟩
    have h : Φ (Ideal.Quotient.mk _ d) = x := by rw [hdx]; exact Φ.apply_symm_apply x
    exact h
  · intro d hd
    rw [gaussSummand_eq_prod hζ ε hψ X c hc d (fun v hv => by
      simpa only [OneMemClass.coe_one, mul_one] using hT.2 d hd v hv 1)]
    rw [← Finset.prod_coe_sort (divisorPlaces S (unitOf c hc))]
    refine Finset.prod_congr rfl fun v _ => ?_
    show localTerm hζ ε ψ X c hc v.1 d =
      localTerm hζ ε ψ X c hc v.1 (residueLift (Ideal.Quotient.mk (I v) d))
    symm
    exact localTerm_eq_of_sub_mem hζ htame ε hψ X c hc v.2
      (valuation_eq_one_of_isUnit c hc v.2 (hunit d hd v))
      (Ideal.Quotient.eq.mp (mk_residueLift (Ideal.Quotient.mk (I v) d)))

end Symbol

end Langlands.KazhdanPatterson.KPRankTwoGaussFactor
