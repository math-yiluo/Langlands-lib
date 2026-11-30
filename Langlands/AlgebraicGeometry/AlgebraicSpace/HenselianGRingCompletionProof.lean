import Langlands.AlgebraicGeometry.AlgebraicSpace.HenselianGRingCompletionStatement
import Langlands.AlgebraicGeometry.AlgebraicSpace.HenselianCharZeroCompletionProof
import Langlands.AlgebraicGeometry.PointTopology.HenselianEtalePointProof
import Langlands.AlgebraicGeometry.PointTopology.HenselianValuationRingProof
import Langlands.AnthropicFLT.Theorems.Thm_IsRegularLocalRing_isDomain
import Langlands.Analysis.UltrametricCompletion
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.RingTheory.LocalProperties.Reduced

/-!
# Henselian fields with a G-ring valuation ring are algebraically closed in their completion

This module proves `HenselianGRingAlgebraicallyClosedInCompletionStatement`, the
excellent-valuation-ring case of the remark after Corollary 5.12 in Brian Conrad, *Weil and
Grothendieck approaches to adelic points* (2011), printed p.20, under the G-ring part of
excellence.

In characteristic zero the result is `henselianCharZeroAlgebraicallyClosedInCompletion`. In
characteristic `p`, a power `x ^ p ^ n` of an algebraic element `x` of the completion is
separable, hence lies in `K` by `henselianSeparablyClosedInCompletion`. It remains to descend
`p`-th roots. An element of the valuation ring `O` with a `p`-th root in the completion of `K`
has a `p`-th root in the adic completion of the local ring of `O`. The generic formal fibre
stays reduced after every finite purely inseparable extension of the fraction field, by the
G-ring hypothesis, and this forces a `p`-th root in `K`.
-/

noncomputable section

universe u v

open Polynomial IsLocalRing TensorProduct
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.CommutativeAlgebra

namespace Langlands.AlgebraicGeometry.AlgebraicSpace

namespace HenselianGRingCompletion

/-- A regular ring is reduced: its localizations at maximal ideals are regular local
rings, hence domains. -/
theorem isReduced_of_isRegularRing (R : Type*) [CommRing R] [IsRegularRing R] :
    IsReduced R := by
  apply isReduced_ofLocalizationMaximal
  intro m hm
  have := IsRegularLocalRing.isDomainFLT (Localization.AtPrime m)
  infer_instance

/-- Let `k` be a field of characteristic `p` and `F` a nonzero `k`-algebra that stays
reduced after every finite purely inseparable extension of `k`. An element of `k` with a
`p`-th root in `F` has a `p`-th root in `k`. -/
theorem exists_pow_eq_of_reduced_tensor {k : Type u} [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] {F : Type v} [CommRing F] [Algebra k F] [Nontrivial F]
    (hred : ∀ (k' : Type u) [Field k'] [Algebra k k'] [FiniteDimensional k k']
      [IsPurelyInseparable k k'], IsReduced (k' ⊗[k] F))
    (b : k) (y : F) (hy : y ^ p = algebraMap k F b) : ∃ c : k, c ^ p = b := by
  by_contra hc
  push Not at hc
  have hirr : Irreducible (X ^ p - C b : k[X]) :=
    X_pow_sub_C_irreducible_of_prime hp.out hc
  have := Fact.mk hirr
  have hmonic : (X ^ p - C b : k[X]).Monic := monic_X_pow_sub_C b hp.out.ne_zero
  let k' := AdjoinRoot (X ^ p - C b : k[X])
  let r : k' := AdjoinRoot.root _
  have hr : r ^ p = algebraMap k k' b := by
    have h := AdjoinRoot.eval₂_root (X ^ p - C b : k[X])
    rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, sub_eq_zero] at h
    rw [AdjoinRoot.algebraMap_eq]
    exact h
  have : FiniteDimensional k k' := hmonic.finite_adjoinRoot
  have : CharP k' p := charP_of_injective_algebraMap (algebraMap k k').injective p
  have : ExpChar k p := ExpChar.prime hp.out
  have hpow : ∀ x : k', x ^ p ∈ (algebraMap k k').range := by
    intro x
    have hx : x ∈ Algebra.adjoin k ({r} : Set k') := by
      rw [AdjoinRoot.adjoinRoot_eq_top]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact ⟨b, by rw [hx, hr]⟩
    | algebraMap c => exact ⟨c ^ p, by rw [map_pow]⟩
    | add x y _ _ hx hy => rw [add_pow_char]; exact add_mem hx hy
    | mul x y _ _ hx hy => rw [mul_pow]; exact mul_mem hx hy
  have : IsPurelyInseparable k k' :=
    (isPurelyInseparable_iff_pow_mem k p).mpr fun x => ⟨1, by simpa using hpow x⟩
  have := hred k'
  -- the difference of the two roots is nilpotent, hence zero
  have ht : (r ⊗ₜ[k] (1 : F) - (1 : k') ⊗ₜ[k] y) = 0 := by
    rcases subsingleton_or_nontrivial (k' ⊗[k] F) with h | h
    · exact Subsingleton.elim _ _
    · have : CharP (k' ⊗[k] F) p :=
        charP_of_injective_algebraMap (algebraMap k (k' ⊗[k] F)).injective p
      apply IsReduced.eq_zero
      refine ⟨p, ?_⟩
      rw [sub_pow_char, Algebra.TensorProduct.tmul_pow, Algebra.TensorProduct.tmul_pow,
        one_pow, one_pow, hr, hy, Algebra.algebraMap_eq_smul_one,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul, sub_self]
  rw [sub_eq_zero] at ht
  -- a functional vanishing at `1` and not at the root
  have hrnot : r ∉ LinearMap.range (Algebra.linearMap k k') := by
    rintro ⟨c, hc'⟩
    refine hc c ((algebraMap k k').injective ?_)
    rw [map_pow, ← hr]
    exact congrArg (· ^ p) hc'
  obtain ⟨f, hfr, hf⟩ := Submodule.exists_le_ker_of_notMem hrnot
  have hf1 : f 1 = 0 := hf ⟨1, by simp⟩
  have h := congrArg (fun z => TensorProduct.lid k F (f.rTensor F z)) ht
  simp only [LinearMap.rTensor_tmul, hf1, TensorProduct.lid_tmul, zero_smul] at h
  have h0 : algebraMap k F (f r) = 0 := by rw [Algebra.algebraMap_eq_smul_one]; exact h
  exact hfr ((map_eq_zero_iff _ (algebraMap k F).injective).mp h0)

/-- Let `A` be a local domain of characteristic `p` whose completion is a regular
`A`-algebra. If `b ∈ A` is a `p`-th power in the completion, given by an adic Cauchy
sequence `a`, then the image of `b` in the fraction field `κ(0)` is a `p`-th power. -/
theorem exists_pow_eq_of_regularAlgebra {A : Type u} [CommRing A] [IsDomain A]
    [IsLocalRing A] (p : ℕ) [hp : Fact p.Prime] [CharP A p]
    (hreg : RegularAlgebra A (AdicCompletion (maximalIdeal A) A))
    (b : A) (a : ℕ → A) (hcauchy : ∀ n, a (n + 1) - a n ∈ maximalIdeal A ^ n)
    (hpow : ∀ n, a n ^ p - b ∈ maximalIdeal A ^ n) :
    ∃ c : (⊥ : Ideal A).ResidueField, c ^ p = algebraMap A _ b := by
  have hinj : Function.Injective (algebraMap A (⊥ : Ideal A).ResidueField) :=
    IsFractionRing.injective A _
  have : CharP (⊥ : Ideal A).ResidueField p := charP_of_injective_algebraMap hinj p
  have : Module.Flat A (AdicCompletion (maximalIdeal A) A) := hreg.1
  let seq : AdicCompletion.AdicCauchySequence (maximalIdeal A) A :=
    AdicCompletion.AdicCauchySequence.mk (maximalIdeal A) A a (fun n => by
      rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
      have := Ideal.neg_mem_iff _ |>.mpr (hcauchy n)
      simpa using this)
  let ŷ : AdicCompletion (maximalIdeal A) A := AdicCompletion.mkₐ (maximalIdeal A) seq
  have hŷ : ŷ ^ p = algebraMap A _ b := by
    apply AdicCompletion.ext_evalₐ
    intro n
    rw [map_pow, AdicCompletion.evalₐ_mkₐ, AlgHom.commutes, Ideal.Quotient.algebraMap_eq,
      ← map_pow, Ideal.Quotient.eq]
    exact hpow n
  have : Nontrivial ((⊥ : Ideal A).Fiber (AdicCompletion (maximalIdeal A) A)) := by
    have : Nontrivial (AdicCompletion (maximalIdeal A) A) :=
      (AdicCompletion.evalOneₐ_surjective (maximalIdeal A)).nontrivial
    have hfl := Module.Flat.rTensor_preserves_injective_linearMap
      (M := AdicCompletion (maximalIdeal A) A)
      (Algebra.linearMap A (⊥ : Ideal A).ResidueField) hinj
    refine ⟨⟨1, 0, fun h => ?_⟩⟩
    have h1 : (Algebra.linearMap A (⊥ : Ideal A).ResidueField).rTensor
        (AdicCompletion (maximalIdeal A) A) ((1 : A) ⊗ₜ 1) = 0 := by
      rw [LinearMap.rTensor_tmul, Algebra.linearMap_apply, map_one]
      exact h
    have h2 := hfl (h1.trans (map_zero _).symm)
    have h3 := congrArg (TensorProduct.lid A (AdicCompletion (maximalIdeal A) A)) h2
    simp at h3
  refine exists_pow_eq_of_reduced_tensor p (F := (⊥ : Ideal A).Fiber
    (AdicCompletion (maximalIdeal A) A)) (fun k' _ _ _ _ => ?_) _ (1 ⊗ₜ ŷ) ?_
  · have := (hreg.2 ⊥).2 k'
    exact isReduced_of_isRegularRing _
  · rw [Algebra.TensorProduct.tmul_pow, one_pow, hŷ, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one (A := (⊥ : Ideal A).ResidueField),
      TensorProduct.smul_tmul]

/-- Let `R` be a local domain of characteristic `p` that is a G-ring, embedded in a field
`L`. If `b ∈ R` is a `p`-th power in the completion of `R`, given by an adic Cauchy
sequence `a`, then the image of `b` in `L` is a `p`-th power. -/
theorem exists_pow_eq_of_isGRing_local {R : Type u} [CommRing R] [IsDomain R]
    [IsLocalRing R] (p : ℕ) [hp : Fact p.Prime] [CharP R p] (hG : IsGRing R)
    {L : Type v} [Field L] (φ : R →+* L) (hφ : Function.Injective φ) (b : R) (a : ℕ → R)
    (hcauchy : ∀ n, a (n + 1) - a n ∈ maximalIdeal R ^ n)
    (hpow : ∀ n, a n ^ p - b ∈ maximalIdeal R ^ n) : ∃ c : L, c ^ p = φ b := by
  have hinj : Function.Injective (algebraMap R (Localization.AtPrime (maximalIdeal R))) :=
    IsLocalization.injective _ (maximalIdeal R).primeCompl_le_nonZeroDivisors
  have : CharP (Localization.AtPrime (maximalIdeal R)) p :=
    charP_of_injective_algebraMap hinj p
  have hunit : ∀ y : (maximalIdeal R).primeCompl, IsUnit (φ y) := fun y =>
    IsUnit.mk0 _ fun h => y.2 (by
      rw [hφ (h.trans (map_zero φ).symm)]
      exact zero_mem _)
  let g : Localization.AtPrime (maximalIdeal R) →+* L := IsLocalization.lift hunit
  have hg : ∀ y : R, g (algebraMap R _ y) = φ y := fun y => IsLocalization.lift_eq hunit y
  have hginj : Function.Injective g := by
    rw [IsLocalization.lift_injective_iff]
    intro x y
    exact ⟨fun h => by rw [hinj h], fun h => by rw [hφ h]⟩
  have hmap : ∀ (n : ℕ) (x : R), x ∈ maximalIdeal R ^ n →
      algebraMap R (Localization.AtPrime (maximalIdeal R)) x ∈
        maximalIdeal (Localization.AtPrime (maximalIdeal R)) ^ n := by
    intro n x hx
    have h := IsLocalization.AtPrime.map_eq_maximalIdeal (maximalIdeal R)
      (Localization.AtPrime (maximalIdeal R))
    rw [← h, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hx
  obtain ⟨c, hc⟩ := exists_pow_eq_of_regularAlgebra p (hG.2 (maximalIdeal R))
    (algebraMap R _ b) (fun n => algebraMap R _ (a n))
    (fun n => by
      rw [← map_sub]
      exact hmap n _ (hcauchy n))
    (fun n => by
      rw [← map_pow, ← map_sub]
      exact hmap n _ (hpow n))
  have hbot : (⊥ : Ideal (Localization.AtPrime (maximalIdeal R))).primeCompl ≤
      (IsUnit.submonoid L).comap g := fun x hx =>
    IsUnit.mk0 _ fun h => hx (Ideal.mem_bot.mpr (hginj (h.trans (map_zero g).symm)))
  refine ⟨Ideal.ResidueField.lift ⊥ g bot_le hbot c, ?_⟩
  rw [← map_pow, hc]
  exact (Ideal.ResidueField.lift_algebraMap ⊥ g bot_le hbot _).trans (hg b)

section Valued

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]

local notation "K̂" => UniformSpace.Completion K

/-- Let `K` be a non-archimedean field of characteristic `p` whose valuation ring `O` is a
G-ring. An element `b` of `O` with a `p`-th root in the completion of `K` has a `p`-th
root in `K`. -/
theorem exists_pow_eq_of_isGRing {O : Subring K} (hO : ∀ x : K, x ∈ O ↔ ‖x‖ ≤ 1)
    (hG : IsGRing O) (p : ℕ) [hp : Fact p.Prime] [CharP K p] (b : K) (hb : ‖b‖ ≤ 1)
    (β : K̂) (hβ : β ^ p = algebraMap K K̂ b) : ∃ c : K, c ^ p = b := by
  have : IsLocalRing O := HenselianValuationRing.isLocalRing hO
  have : CharP K̂ p := charP_of_injective_algebraMap (algebraMap K K̂).injective p
  have : CharP O p := RingHom.charP O.subtype O.subtype_injective p
  have hsub : ∀ x y : K̂, ‖x - y‖ ≤ max ‖x‖ ‖y‖ := fun x y => by
    rw [sub_eq_add_neg, ← norm_neg y]
    exact IsUltrametricDist.norm_add_le_max x (-y)
  obtain ⟨π, hπ0, hπ1⟩ := NormedField.exists_norm_lt_one K
  have hπO : π ∈ O := (hO π).2 hπ1.le
  have hπm : (⟨π, hπO⟩ : O) ∈ maximalIdeal O := by
    rw [mem_maximalIdeal, HenselianValuationRing.nonunit_iff hO]
    exact hπ1
  have hpn : ∀ n : ℕ, ‖π‖ ^ n ≤ 1 := fun n => pow_le_one₀ (norm_nonneg _) hπ1.le
  -- small elements lie in powers of the maximal ideal
  have hsmall : ∀ (n : ℕ) (x : O), ‖(x : K)‖ ≤ ‖π‖ ^ n → x ∈ maximalIdeal O ^ n := by
    intro n x hx
    have hπn : π ^ n ≠ 0 := pow_ne_zero n (norm_pos_iff.mp hπ0)
    have hq : (x : K) / π ^ n ∈ O := by
      rw [hO, norm_div, norm_pow]
      exact div_le_one_of_le₀ hx (by positivity)
    have hx' : x = (⟨π, hπO⟩ : O) ^ n * ⟨(x : K) / π ^ n, hq⟩ := by
      apply Subtype.ext
      rw [Subring.coe_mul, Subring.coe_pow, mul_div_cancel₀ _ hπn]
    rw [hx']
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπm n)
  have hβ1 : ‖β‖ ≤ 1 := by
    have h : ‖β‖ ^ p ≤ 1 := by
      rw [← norm_pow, hβ]
      exact (UniformSpace.Completion.norm_coe b).trans_le hb
    by_contra hlt
    exact absurd h (not_le.mpr (one_lt_pow₀ (not_le.mp hlt) hp.out.ne_zero))
  -- approximate the root by elements of `K`
  have happ : ∀ n : ℕ, ∃ a : K, ‖β - (a : K̂)‖ < ‖π‖ ^ n := by
    intro n
    obtain ⟨a, ha⟩ := UniformSpace.Completion.denseRange_coe.exists_dist_lt β (pow_pos hπ0 n)
    exact ⟨a, by rwa [dist_eq_norm] at ha⟩
  choose a ha using happ
  have haO : ∀ n, a n ∈ O := by
    intro n
    rw [hO, ← UniformSpace.Completion.norm_coe]
    have h : ((a n : K) : K̂) = β - (β - (a n : K̂)) := by ring
    rw [h]
    exact (hsub _ _).trans (max_le hβ1 ((ha n).le.trans (hpn n)))
  have hcauchy : ∀ n, (⟨a (n + 1), haO (n + 1)⟩ : O) - ⟨a n, haO n⟩ ∈ maximalIdeal O ^ n := by
    intro n
    apply hsmall
    rw [← UniformSpace.Completion.norm_coe]
    change ‖((a (n + 1) - a n : K) : K̂)‖ ≤ _
    rw [UniformSpace.Completion.coe_sub]
    have h : ((a (n + 1) : K) : K̂) - (a n : K̂) = (β - (a n : K̂)) - (β - (a (n + 1) : K̂)) := by
      ring
    rw [h]
    refine (hsub _ _).trans (max_le (ha n).le ?_)
    exact (ha (n + 1)).le.trans (pow_le_pow_of_le_one (norm_nonneg _) hπ1.le (Nat.le_succ n))
  have hpow : ∀ n, (⟨a n, haO n⟩ : O) ^ p - ⟨b, (hO b).2 hb⟩ ∈ maximalIdeal O ^ n := by
    intro n
    apply hsmall
    rw [← UniformSpace.Completion.norm_coe]
    change ‖algebraMap K K̂ (a n ^ p - b)‖ ≤ _
    rw [map_sub, map_pow, ← hβ, ← sub_pow_char, norm_pow]
    change ‖(a n : K̂) - β‖ ^ p ≤ _
    rw [norm_sub_rev]
    calc ‖β - (a n : K̂)‖ ^ p ≤ ‖β - (a n : K̂)‖ ^ 1 :=
          pow_le_pow_of_le_one (norm_nonneg _) ((ha n).le.trans (hpn n)) hp.out.one_le
      _ = ‖β - (a n : K̂)‖ := pow_one _
      _ ≤ ‖π‖ ^ n := (ha n).le
  obtain ⟨c, hc⟩ := exists_pow_eq_of_isGRing_local p hG O.subtype O.subtype_injective
    ⟨b, (hO b).2 hb⟩ (fun n => ⟨a n, haO n⟩) hcauchy hpow
  exact ⟨c, hc⟩

end Valued

end HenselianGRingCompletion

/-- **A henselian field with a G-ring valuation ring is algebraically closed in its
completion.** In characteristic zero this is the separable case. In characteristic `p` a
power `x ^ p ^ n` of an algebraic element `x` of the completion is separable, hence in
`K`, and `p`-th roots descend by `exists_pow_eq_of_isGRing`. -/
theorem henselianGRingAlgebraicallyClosedInCompletion :
    HenselianGRingAlgebraicallyClosedInCompletionStatement.{u} := by
  intro K _ _ O hO hK hG
  obtain ⟨p, hpK⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hpp | hp0
  · have := Fact.mk hpp
    have : ExpChar K p := ExpChar.prime hpp
    have : CharP (UniformSpace.Completion K) p :=
      charP_of_injective_algebraMap (algebraMap K (UniformSpace.Completion K)).injective p
    -- `p`-th roots of elements of the valuation ring descend
    have hroot1 : ∀ (b : K) (β : UniformSpace.Completion K), ‖b‖ ≤ 1 →
        β ^ p = algebraMap K (UniformSpace.Completion K) b →
        β ∈ Set.range (algebraMap K (UniformSpace.Completion K)) := by
      intro b β hb hβ
      obtain ⟨c, hc⟩ := HenselianGRingCompletion.exists_pow_eq_of_isGRing hO hG p b hb β hβ
      refine ⟨c, ?_⟩
      have h0 : (algebraMap K (UniformSpace.Completion K) c - β) ^ p = 0 := by
        rw [sub_pow_char, ← map_pow, hc, hβ, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)
    -- `p`-th roots of all elements descend
    have hroot : ∀ (b : K) (β : UniformSpace.Completion K),
        β ^ p = algebraMap K (UniformSpace.Completion K) b →
        β ∈ Set.range (algebraMap K (UniformSpace.Completion K)) := by
      intro b β hβ
      rcases le_or_gt ‖b‖ 1 with hb | hb
      · exact hroot1 b β hb hβ
      · have hb' : ‖b⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          exact inv_le_one_of_one_le₀ hb.le
        obtain ⟨c, hc⟩ := hroot1 b⁻¹ β⁻¹ hb' (by rw [inv_pow, hβ, map_inv₀])
        exact ⟨c⁻¹, by rw [map_inv₀, hc, inv_inv]⟩
    have hdesc : ∀ (n : ℕ) (x : UniformSpace.Completion K),
        x ^ p ^ n ∈ Set.range (algebraMap K (UniformSpace.Completion K)) →
        x ∈ Set.range (algebraMap K (UniformSpace.Completion K)) := by
      intro n
      induction n with
      | zero =>
        intro x hx
        simpa using hx
      | succ n ih =>
        intro x hx
        apply ih
        rw [pow_succ, pow_mul] at hx
        obtain ⟨b, hb⟩ := hx
        exact hroot b (x ^ p ^ n) hb.symm
    rw [eq_bot_iff]
    intro x hx
    have hint : IsIntegral K x := (mem_algebraicClosure_iff.mp hx).isIntegral
    obtain ⟨g, h1, n, h2⟩ := (minpoly.irreducible hint).hasSeparableContraction p
    have hsep : IsSeparable K (x ^ p ^ n) := h1.of_dvd <| minpoly.dvd K _ <| by
      simpa only [expand_aeval, minpoly.aeval] using congr(aeval x $h2)
    have hmem : x ^ p ^ n ∈ separableClosure K (UniformSpace.Completion K) := hsep
    rw [henselianSeparablyClosedInCompletion K hK, IntermediateField.mem_bot] at hmem
    rw [IntermediateField.mem_bot]
    exact hdesc n x hmem
  · subst hp0
    have : CharZero K := CharP.charP_to_charZero K
    exact henselianCharZeroAlgebraicallyClosedInCompletion K hK inferInstance

end Langlands.AlgebraicGeometry.AlgebraicSpace
