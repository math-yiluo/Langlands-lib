import Langlands.Correspondence.Laumon.LaurentKummerGaloisLift
import Langlands.Correspondence.Laumon.CompletionGaloisProof
import Langlands.Correspondence.Laumon.CompletionConstants
import Langlands.Correspondence.Laumon.TameCoverFibres
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Proof of the lifting of automorphisms along a Kummer and constant extension of the end field

This module proves `LaurentKummerGaloisLiftStatement` (`laurentKummerGaloisLift`): for a finite
extension `k'` of a field `k`, `n ≥ 1`, and the homomorphism
`j = endKummerMap k k' n : endField k → k'((u))` (constants to constants, `t ↦ u ^ n`), an
automorphism over the end field of the algebraic closure `Ω̄` of its separable closure that fixes
the elements mapped to `k'` and to `u` by an embedding `ψ : Ω̄ → k'((u))^alg` extending `j` is
induced through `ψ` by an automorphism of `k'((u))^alg` over `k'((u))`.

The proof has three parts.

* Field theory (`exists_algEquiv_comp_eq_of_restriction_surjective`,
  `exists_algEquiv_comp_eq_of_isSepClosure`): let `K ⊆ C` be fields, `Ω` a separable closure of
  `K` embedded over `K` in an algebraic extension `S` of `C`, such that every automorphism of
  `Ω` over `K` is the restriction of an automorphism of `S` over `C`. Then automorphisms over `K`
  of the algebraic closure of `Ω` extend, through any embedding compatible with `K → C`, to
  automorphisms over `C` of any algebraically closed field algebraic over `C`. For `K` the end
  field and `C = k((t))` the hypothesis is the Library's `henselianCompletionGalois`.
* Laurent series (`eq_sum_laurentKummerComponent`): every element of `k'((u))` is a combination
  of the products `c u ^ i`, with `c` in a basis of `k'` over `k` and `0 ≤ i < n`, with
  coefficients in the image of `k((t))` under `t ↦ u ^ n`. Hence `k'((u))` is integral over that
  image (`laurentKummerMap_isIntegral`), and a homomorphism from `k'((u))` is determined by its
  values on that image, on `k'` and at `u` (`laurentSeries_ringHom_ext`).
* The automorphism obtained over `k((t))` fixes `k'` and `u`, because they are values of `ψ` at
  elements fixed by the given automorphism (`exists_apply_eq_constant_and_variable`).
-/

noncomputable section

universe u

namespace Langlands.FieldTheory

section Abstract

variable {K C S Ω Λb : Type*} [Field K] [Field C] [Field S] [Field Ω] [Field Λb]
  [Algebra K C] [Algebra C S] [Algebra K S] [IsScalarTower K C S] [Algebra K Ω] [Algebra Ω S]
  [IsScalarTower K Ω S] [Normal K Ω] [Algebra C Λb] [IsAlgClosed Λb] [Algebra.IsAlgebraic C S]
  [Algebra.IsAlgebraic C Λb]

/-- **Lifting automorphisms through a surjective restriction.** Let `C` be a field extension
of a field `K`, `S` an algebraic field extension of `C` and `Ω` a normal field extension of `K`
with a `K`-embedding into `S`, such that every `K`-automorphism of `Ω` is the restriction of a
`C`-automorphism of `S`. Let `Λb` be an algebraically closed field, algebraic over `C`, and
`ψ₀ : Ω → Λb` a ring homomorphism whose restriction to `K` is `K → C → Λb`. Then for every
`K`-automorphism `σ` of `Ω` there is a `C`-automorphism `α` of `Λb` with `α ∘ ψ₀ = ψ₀ ∘ σ`. -/
theorem exists_algEquiv_comp_eq_of_restriction_surjective
    (hsurj : ∀ σ : Ω ≃ₐ[K] Ω, ∃ σ' : S ≃ₐ[C] S,
      ∀ x : Ω, σ' (algebraMap Ω S x) = algebraMap Ω S (σ x))
    (ψ₀ : Ω →+* Λb)
    (hψ₀ : ∀ a : K, ψ₀ (algebraMap K Ω a) = algebraMap C Λb (algebraMap K C a))
    (σ : Ω ≃ₐ[K] Ω) : ∃ α : Λb ≃ₐ[C] Λb, ∀ x : Ω, α (ψ₀ x) = ψ₀ (σ x) := by
  let _ : Algebra K Λb := ((algebraMap C Λb).comp (algebraMap K C)).toAlgebra
  have : IsScalarTower K C Λb := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let χ : S →ₐ[C] Λb := IsAlgClosed.lift
  let _ : Algebra Ω Λb := ψ₀.toAlgebra
  have : IsScalarTower K Ω Λb := IsScalarTower.of_algebraMap_eq fun a => (hψ₀ a).symm
  let χ₁ : Ω →ₐ[K] Λb := (χ.restrictScalars K).comp (IsScalarTower.toAlgHom K Ω S)
  let β : Ω ≃ₐ[K] Ω := Normal.algHomEquivAut K Λb Ω χ₁
  have hβ : ∀ x : Ω, ψ₀ (β x) = χ (algebraMap Ω S x) := fun x =>
    DFunLike.congr_fun ((Normal.algHomEquivAut K Λb Ω).symm_apply_apply χ₁) x
  obtain ⟨βC, hβC⟩ := hsurj β
  obtain ⟨τC, hτC⟩ := hsurj σ
  let χ' : S →ₐ[C] Λb := χ.comp βC.symm.toAlgHom
  have hχ' : ∀ x : Ω, χ' (algebraMap Ω S x) = ψ₀ x := by
    intro x
    have h1 : βC.symm (algebraMap Ω S x) = algebraMap Ω S (β.symm x) := by
      rw [AlgEquiv.symm_apply_eq, hβC, AlgEquiv.apply_symm_apply]
    change χ (βC.symm (algebraMap Ω S x)) = ψ₀ x
    rw [h1, ← hβ, AlgEquiv.apply_symm_apply]
  let _ : Algebra S Λb := χ'.toRingHom.toAlgebra
  have : IsScalarTower C S Λb := IsScalarTower.of_algebraMap_eq fun c => (χ'.commutes c).symm
  have : Normal C Λb :=
    normal_iff.mpr fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩
  refine ⟨τC.liftNormal Λb, fun x => ?_⟩
  have h2 := τC.liftNormal_commutes Λb (algebraMap Ω S x)
  change τC.liftNormal Λb (χ' (algebraMap Ω S x)) = χ' (τC (algebraMap Ω S x)) at h2
  rw [hχ', hτC, hχ'] at h2
  exact h2

end Abstract

/-- An element of a field `B` integral over an algebraically closed field `A`, through a
homomorphism `ψ : A → B`, is a value of `ψ`. -/
theorem exists_apply_eq_of_isIntegralElem {A B : Type*} [Field A] [IsAlgClosed A] [Field B]
    (ψ : A →+* B) {y : B} (hy : ψ.IsIntegralElem y) : ∃ x : A, ψ x = y := by
  let _ : Algebra A B := ψ.toAlgebra
  obtain ⟨x, hx⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := A)
    (K := integralClosure A B)).2 ⟨y, hy⟩
  exact ⟨x, congrArg Subtype.val hx⟩

end Langlands.FieldTheory

namespace Langlands.Henniart.Laumon

open Polynomial

section Coefficients

/-- For an injective additive homomorphism `f` of ordered cancellative additive monoids with
`f g ≤ f g' ↔ g ≤ g'`, the coefficient of `HahnSeries.embDomainRingHom f x` at `f a` is the
coefficient of `x` at `a`. -/
theorem embDomainRingHom_coeff {Γ Γ' R : Type*} [AddCommMonoid Γ] [PartialOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [AddCommMonoid Γ'] [PartialOrder Γ']
    [IsOrderedCancelAddMonoid Γ'] [NonAssocSemiring R] (f : Γ →+ Γ')
    (hfi : Function.Injective f) (hf : ∀ g g' : Γ, f g ≤ f g' ↔ g ≤ g') (x : HahnSeries Γ R)
    (a : Γ) : (HahnSeries.embDomainRingHom f hfi hf x).coeff (f a) = x.coeff a :=
  HahnSeries.embDomain_coeff (f := ⟨⟨f, hfi⟩, hf _ _⟩)

/-- For an injective additive homomorphism `f` of ordered cancellative additive monoids with
`f g ≤ f g' ↔ g ≤ g'`, the coefficients of `HahnSeries.embDomainRingHom f x` outside the range
of `f` are zero. -/
theorem embDomainRingHom_coeff_of_notMem_range {Γ Γ' R : Type*} [AddCommMonoid Γ]
    [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ] [AddCommMonoid Γ'] [PartialOrder Γ']
    [IsOrderedCancelAddMonoid Γ'] [NonAssocSemiring R] (f : Γ →+ Γ')
    (hfi : Function.Injective f) (hf : ∀ g g' : Γ, f g ≤ f g' ↔ g ≤ g') (x : HahnSeries Γ R)
    {b : Γ'} (hb : b ∉ Set.range f) : (HahnSeries.embDomainRingHom f hfi hf x).coeff b = 0 :=
  HahnSeries.embDomain_of_notMem_range (f := ⟨⟨f, hfi⟩, hf _ _⟩) hb

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) [NeZero n]

/-- For `n ≥ 1`, the coefficient of `u ^ (n q)` in the image of a Laurent series `x` over `k`
under `laurentKummerMap k k' n` (`t ↦ u ^ n`) is the image in `k'` of the coefficient of `t ^ q`
in `x`. -/
theorem laurentKummerMap_coeff_mul (x : LaurentSeries k) (q : ℤ) :
    (laurentKummerMap k k' n x).coeff ((n : ℤ) * q) = algebraMap k k' (x.coeff q) := by
  have h : (n : ℤ) * q = (n • AddMonoidHom.id ℤ) q := by simp
  rw [h]
  exact embDomainRingHom_coeff _ _ _ _ q

/-- For `n ≥ 1`, the coefficients of the image of a Laurent series under
`laurentKummerMap k k' n` (`t ↦ u ^ n`) at the exponents not divisible by `n` are zero. -/
theorem laurentKummerMap_coeff_of_not_dvd (x : LaurentSeries k) {m : ℤ} (hm : ¬ (n : ℤ) ∣ m) :
    (laurentKummerMap k k' n x).coeff m = 0 := by
  refine embDomainRingHom_coeff_of_notMem_range _ _ _ _ ?_
  rintro ⟨q, rfl⟩
  exact hm ⟨q, by simp⟩

end Coefficients

section Components

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) [NeZero n]

/-- For `n ≥ 1`, a basis `b` of `k'` over `k` and a Laurent series `f` over `k'`, the support of
`q ↦ (f.coeff (n q + i))_l`, the `l`-th coordinate of the coefficient of `u ^ (n q + i)`, is
bounded below. -/
theorem bddBelow_support_laurentKummerComponent {ι : Type*} (b : Module.Basis ι k k')
    (f : LaurentSeries k') (i : ℕ) (l : ι) :
    BddBelow (Function.support fun q : ℤ => b.repr (f.coeff ((n : ℤ) * q + i)) l) := by
  refine ⟨min (f.order - i) 0, fun q hq => ?_⟩
  have hne : f.coeff ((n : ℤ) * q + i) ≠ 0 := by
    intro h0
    apply hq
    change b.repr (f.coeff ((n : ℤ) * q + i)) l = 0
    rw [h0, map_zero, Finsupp.zero_apply]
  have hord := HahnSeries.order_le_of_coeff_ne_zero hne
  have hn : (1 : ℤ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  by_contra hcon
  rw [not_le, lt_min_iff] at hcon
  nlinarith [hcon.1, hcon.2]

/-- **The components of a Laurent series over `k'` in `u` relative to `k((u ^ n))`.** For
`n ≥ 1`, a basis `b` of `k'` over `k`, an index `l` and `i : ℕ`, the Laurent series over `k` whose
coefficient of `t ^ q` is the `l`-th coordinate of the coefficient of `u ^ (n q + i)` of `f`. -/
def laurentKummerComponent {ι : Type*} (b : Module.Basis ι k k') (f : LaurentSeries k') (i : ℕ)
    (l : ι) : LaurentSeries k :=
  HahnSeries.ofSuppBddBelow (fun q : ℤ => b.repr (f.coeff ((n : ℤ) * q + i)) l)
    (bddBelow_support_laurentKummerComponent k k' n b f i l)

theorem laurentKummerComponent_coeff {ι : Type*} (b : Module.Basis ι k k')
    (f : LaurentSeries k') (i : ℕ) (l : ι) (q : ℤ) :
    (laurentKummerComponent k k' n b f i l).coeff q = b.repr (f.coeff ((n : ℤ) * q + i)) l :=
  rfl

/-- **A Laurent series over `k'` in `u` is a combination of the `c u ^ i`, `0 ≤ i < n`, with
coefficients in `k((u ^ n))`.** For `n ≥ 1` and a finite basis `b` of `k'` over `k`,
`f = ∑_{i < n} ∑_l b_l u ^ i j(f_{i,l})`, where `j` is `laurentKummerMap k k' n` and `f_{i,l}` is
`laurentKummerComponent k k' n b f i l`. -/
theorem eq_sum_laurentKummerComponent {ι : Type*} [Fintype ι] (b : Module.Basis ι k k')
    (f : LaurentSeries k') :
    f = ∑ i ∈ Finset.range n, ∑ l : ι, HahnSeries.C (b l) *
      (HahnSeries.single (i : ℤ) (1 : k') *
        laurentKummerMap k k' n (laurentKummerComponent k k' n b f i l)) := by
  ext m
  have hterm : ∀ (i : ℕ) (l : ι), (HahnSeries.C (b l) * (HahnSeries.single (i : ℤ) (1 : k') *
      laurentKummerMap k k' n (laurentKummerComponent k k' n b f i l))).coeff m =
      b l * (laurentKummerMap k k' n (laurentKummerComponent k k' n b f i l)).coeff (m - i) := by
    intro i l
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
    have h := HahnSeries.coeff_single_mul_add (r := (1 : k'))
      (x := laurentKummerMap k k' n (laurentKummerComponent k k' n b f i l)) (a := m - i)
      (b := (i : ℤ))
    rw [sub_add_cancel, one_mul] at h
    rw [h]
  rw [HahnSeries.coeff_sum]
  simp_rw [HahnSeries.coeff_sum, hterm]
  have hn : (0 : ℤ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hr0 : 0 ≤ m % n := Int.emod_nonneg m hn.ne'
  have hrn : m % n < n := Int.emod_lt_of_pos m hn
  have hi₀ : ((m % n).toNat : ℤ) = m % n := Int.toNat_of_nonneg hr0
  have hdiv : m % n + n * (m / n) = m := Int.emod_add_mul_ediv m n
  rw [Finset.sum_eq_single (m % n).toNat]
  · have hq : m - ((m % n).toNat : ℤ) = n * (m / n) := by rw [hi₀]; linarith
    have hc : ∀ l : ι, (laurentKummerComponent k k' n b f (m % n).toNat l).coeff (m / n) =
        b.repr (f.coeff m) l := by
      intro l
      rw [laurentKummerComponent_coeff, hi₀, show (n : ℤ) * (m / n) + m % n = m by linarith]
    simp_rw [hq, laurentKummerMap_coeff_mul, hc]
    conv_lhs => rw [← b.sum_repr (f.coeff m)]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Algebra.smul_def, mul_comm]
  · intro i hi hne
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [laurentKummerMap_coeff_of_not_dvd, mul_zero]
    rintro ⟨q, hq⟩
    apply hne
    have hin : (i : ℤ) < n := by exact_mod_cast Finset.mem_range.mp hi
    have hmi : m = i + n * q := by linarith
    have h1 : m % n = i := by
      rw [hmi, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg i) hin]
    exact Int.toNat_natCast i ▸ congrArg Int.toNat h1.symm
  · intro h
    exact absurd (Finset.mem_range.mpr (by
      have : ((m % n).toNat : ℤ) < n := by rw [hi₀]; exact hrn
      exact_mod_cast this)) h

/-- For a finite extension `k'` of `k` and `n ≥ 1`, every Laurent series over `k'` in `u` lies in
the subring generated by the image of `k((t))` under `t ↦ u ^ n`, the constants `k'` and `u`. -/
theorem mem_closure_laurentKummerMap [Module.Finite k k'] (f : LaurentSeries k') :
    f ∈ Subring.closure (Set.range (laurentKummerMap k k' n) ∪
      Set.range (HahnSeries.C : k' →+* LaurentSeries k') ∪ {HahnSeries.single 1 1}) := by
  rw [eq_sum_laurentKummerComponent k k' n (Module.finBasis k k') f]
  refine Subring.sum_mem _ fun i _ => Subring.sum_mem _ fun l _ => ?_
  refine Subring.mul_mem _ (Subring.subset_closure (Or.inl (Or.inr ⟨_, rfl⟩)))
    (Subring.mul_mem _ ?_ (Subring.subset_closure (Or.inl (Or.inl ⟨_, rfl⟩))))
  have h : (HahnSeries.single (i : ℤ) (1 : k') : LaurentSeries k') =
      HahnSeries.single 1 1 ^ i := by
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rw [h]
  refine pow_mem ?_ i
  exact Subring.subset_closure (Or.inr (Set.mem_singleton _))

end Components

section Integral

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) [NeZero n]

/-- For `n ≥ 1`, the map `laurentKummerMap k k' n` (`t ↦ u ^ n`) sends the constant series of
`a : k` to the constant series of its image in `k'`. -/
theorem laurentKummerMap_comp_C :
    (laurentKummerMap k k' n).comp (HahnSeries.C : k →+* LaurentSeries k) =
      (HahnSeries.C : k' →+* LaurentSeries k').comp (algebraMap k k') := by
  refine RingHom.ext fun a => ?_
  exact (laurentKummerMap_single k k' n 0 a).trans (by simp [HahnSeries.C_apply])

/-- For `n ≥ 1`, the image of the variable `t` under `laurentKummerMap k k' n` is `u ^ n`. -/
theorem laurentKummerMap_single_one :
    laurentKummerMap k k' n (HahnSeries.single 1 1) =
      (HahnSeries.single 1 1 : LaurentSeries k') ^ n := by
  rw [laurentKummerMap_single, HahnSeries.single_pow]
  simp

/-- Two ring homomorphisms from `k'((u))`, for `k'` finite over `k` and `n ≥ 1`, that agree on
the image of `k((t))` under `t ↦ u ^ n`, on the constants `k'` and at `u` are equal. -/
theorem laurentSeries_ringHom_ext [Module.Finite k k'] {R : Type*} [Ring R]
    {φ₁ φ₂ : LaurentSeries k' →+* R}
    (h₁ : ∀ x, φ₁ (laurentKummerMap k k' n x) = φ₂ (laurentKummerMap k k' n x))
    (h₂ : ∀ c : k', φ₁ (HahnSeries.C c) = φ₂ (HahnSeries.C c))
    (h₃ : φ₁ (HahnSeries.single 1 1) = φ₂ (HahnSeries.single 1 1)) : φ₁ = φ₂ := by
  have hle : Subring.closure (Set.range (laurentKummerMap k k' n) ∪
      Set.range (HahnSeries.C : k' →+* LaurentSeries k') ∪ {HahnSeries.single 1 1}) ≤
      RingHom.eqLocus φ₁ φ₂ := by
    refine Subring.closure_le.mpr ?_
    rintro x ((⟨y, rfl⟩ | ⟨c, rfl⟩) | hx)
    · exact h₁ y
    · exact h₂ c
    · rw [Set.mem_singleton_iff.mp hx]
      exact h₃
  exact RingHom.ext fun f => hle (mem_closure_laurentKummerMap k k' n f)

/-- For a finite extension `k'` of `k` and `n ≥ 1`, the field `k'((u))` is integral over
`k((t))` through `t ↦ u ^ n`. -/
theorem laurentKummerMap_isIntegral [Module.Finite k k'] :
    (laurentKummerMap k k' n).IsIntegral := by
  let _ : Algebra (LaurentSeries k) (LaurentSeries k') := (laurentKummerMap k k' n).toAlgebra
  have hle : Subring.closure (Set.range (laurentKummerMap k k' n) ∪
      Set.range (HahnSeries.C : k' →+* LaurentSeries k') ∪ {HahnSeries.single 1 1}) ≤
      (integralClosure (LaurentSeries k) (LaurentSeries k')).toSubring := by
    refine Subring.closure_le.mpr ?_
    rintro x ((⟨y, rfl⟩ | ⟨c, rfl⟩) | hx)
    · exact isIntegral_algebraMap (R := LaurentSeries k) (A := LaurentSeries k') (x := y)
    · refine ⟨(minpoly k c).map (HahnSeries.C : k →+* LaurentSeries k),
        (minpoly.monic (Algebra.IsIntegral.isIntegral c)).map _, ?_⟩
      rw [Polynomial.eval₂_map]
      change Polynomial.eval₂ ((laurentKummerMap k k' n).comp HahnSeries.C)
        (HahnSeries.C c) (minpoly k c) = 0
      rw [laurentKummerMap_comp_C, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def,
        minpoly.aeval, map_zero]
    · rw [Set.mem_singleton_iff.mp hx]
      refine IsIntegral.of_pow (Nat.pos_of_ne_zero (NeZero.ne n)) ?_
      rw [← laurentKummerMap_single_one k k' n]
      exact isIntegral_algebraMap (R := LaurentSeries k) (A := LaurentSeries k')
        (x := HahnSeries.single 1 1)
  exact fun f => hle (mem_closure_laurentKummerMap k k' n f)

end Integral

section Range

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] (n : ℕ) [NeZero n]

/-- Let `A` be an algebraically closed field with a homomorphism `κ` from the end field and
`ψ : A → B` a homomorphism to a field `B` with a homomorphism `ι` from `k'((u))` such that
`ψ ∘ κ = ι ∘ endKummerMap k k' n`, `n ≥ 1`. If `k'` is finite over `k`, the images in `B` of
the constants `k'` and of the variable `u` are values of `ψ`. -/
theorem exists_apply_eq_constant_and_variable [Module.Finite k k'] {A B : Type*} [Field A]
    [IsAlgClosed A] [Field B] (κ : endField k →+* A) (ι : LaurentSeries k' →+* B) (ψ : A →+* B)
    (hψ : ∀ a, ψ (κ a) = ι (endKummerMap k k' n a)) :
    (∀ c : k', ∃ x : A, ψ x = ι (HahnSeries.C c)) ∧ ∃ x : A, ψ x = ι (HahnSeries.single 1 1) := by
  refine ⟨fun c => Langlands.FieldTheory.exists_apply_eq_of_isIntegralElem ψ ?_,
    Langlands.FieldTheory.exists_apply_eq_of_isIntegralElem ψ ?_⟩
  · refine ⟨(minpoly k c).map (κ.comp ((endRing k).subtype.comp (endConstantHom k))),
      (minpoly.monic (Algebra.IsIntegral.isIntegral c)).map _, ?_⟩
    have hcomp : ψ.comp (κ.comp ((endRing k).subtype.comp (endConstantHom k))) =
        (ι.comp (HahnSeries.C : k' →+* LaurentSeries k')).comp (algebraMap k k') := by
      refine RingHom.ext fun a => ?_
      change ψ (κ (((endRing k).subtype.comp (endConstantHom k)) a)) = _
      rw [hψ, endKummerMap_constant]
      rfl
    rw [Polynomial.eval₂_map, hcomp]
    change Polynomial.eval₂ ((ι.comp (HahnSeries.C : k' →+* LaurentSeries k')).comp
      (algebraMap k k')) ((ι.comp (HahnSeries.C : k' →+* LaurentSeries k')) c) (minpoly k c) = 0
    rw [← Polynomial.hom_eval₂, ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  · refine ⟨Polynomial.X ^ n - Polynomial.C
        (κ ((endUniformizer k .zero : endRing k) : endField k)),
      Polynomial.monic_X_pow_sub_C _ (NeZero.ne n), ?_⟩
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C, hψ,
      endKummerMap_endUniformizer, laurentUnit_val, map_pow, sub_self]

end Range

section Lift

section AbstractLift

variable {K Ω : Type u} {C S Λb : Type*} [Field K] [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [Field C] [Field S] [Field Λb] [Algebra K C] [Algebra C S] [Algebra K S] [IsScalarTower K C S]
  [Algebra Ω S] [IsScalarTower K Ω S] [Algebra C Λb] [IsAlgClosed Λb] [Algebra.IsAlgebraic C S]
  [Algebra.IsAlgebraic C Λb]

/-- **Lifting automorphisms of the algebraic closure of a separable closure.** Let `C` be a field
extension of a field `K`, `S` an algebraic field extension of `C` and `Ω` a separable closure of
`K` with a `K`-embedding into `S`, such that every `K`-automorphism of `Ω` is the restriction of
a `C`-automorphism of `S`. Let `Λb` be an algebraically closed field, algebraic over `C`, and
`Ω̄ = AlgebraicClosure Ω`. For a ring homomorphism `ψ : Ω̄ → Λb` whose restriction to `K` is
`K → C → Λb` and a ring automorphism `τ` of `Ω̄` fixing the image of `K`, there is a
`C`-automorphism `α` of `Λb` with `α ∘ ψ = ψ ∘ τ`. -/
theorem exists_algEquiv_comp_eq_of_isSepClosure
    (hsurj : ∀ σ : Ω ≃ₐ[K] Ω, ∃ σ' : S ≃ₐ[C] S,
      ∀ x : Ω, σ' (algebraMap Ω S x) = algebraMap Ω S (σ x))
    (ψ : AlgebraicClosure Ω →+* Λb)
    (hψ : ∀ a : K, ψ (algebraMap K (AlgebraicClosure Ω) a) = algebraMap C Λb (algebraMap K C a))
    (τ : AlgebraicClosure Ω ≃+* AlgebraicClosure Ω)
    (hτK : ∀ a : K, τ (algebraMap K (AlgebraicClosure Ω) a) =
      algebraMap K (AlgebraicClosure Ω) a) :
    ∃ α : Λb ≃ₐ[C] Λb, ∀ x, α (ψ x) = ψ (τ x) := by
  have hsc : IsSepClosed Ω := IsSepClosure.sep_closed K
  have hnorm : Normal K Ω := IsGalois.to_normal (F := K) (E := Ω)
  let τK : AlgebraicClosure Ω ≃ₐ[K] AlgebraicClosure Ω := AlgEquiv.ofRingEquiv (f := τ) hτK
  obtain ⟨σ, hσ⟩ : ∃ σ : Gal(Ω/K), fieldGaloisLift K Ω σ = τK :=
    ⟨(fieldGaloisLift K Ω).symm τK, MulEquiv.apply_symm_apply _ _⟩
  have hστ : ∀ x : Ω, τ (algebraMap Ω (AlgebraicClosure Ω) x) =
      algebraMap Ω (AlgebraicClosure Ω) (σ x) := fun x =>
    (DFunLike.congr_fun hσ (algebraMap Ω (AlgebraicClosure Ω) x)).symm.trans
      (fieldGaloisLift_algebraMap K Ω σ x)
  obtain ⟨α, hα⟩ := Langlands.FieldTheory.exists_algEquiv_comp_eq_of_restriction_surjective
    (K := K) (C := C) (S := S) (Ω := Ω) (Λb := Λb) hsurj
    (ψ.comp (algebraMap Ω (AlgebraicClosure Ω)))
    (fun a => by
      change ψ (algebraMap Ω (AlgebraicClosure Ω) (algebraMap K Ω a)) = _
      rw [← IsScalarTower.algebraMap_apply K Ω (AlgebraicClosure Ω)]
      exact hψ a) σ
  have hpi : IsPurelyInseparable Ω (AlgebraicClosure Ω) :=
    Algebra.IsAlgebraic.isPurelyInseparable_of_isSepClosed
  have hαψ : ((α : Λb →+* Λb).comp ψ) = ψ.comp (τ : AlgebraicClosure Ω →+* AlgebraicClosure Ω) := by
    refine IsPurelyInseparable.injective_comp_algebraMap Ω (AlgebraicClosure Ω) Λb ?_
    refine RingHom.ext fun x => ?_
    change α (ψ (algebraMap Ω (AlgebraicClosure Ω) x)) =
      ψ (τ (algebraMap Ω (AlgebraicClosure Ω) x))
    rw [hστ]
    exact hα x
  exact ⟨α, fun x => RingHom.congr_fun hαψ x⟩

end AbstractLift

/-- **Lifting automorphisms along a Kummer and constant extension of the end field**: proof of
`LaurentKummerGaloisLiftStatement`. Restriction from the Galois group of the separable closure of
`k((t))` to that of the end field is surjective (`henselianCompletionGalois`), the algebraic
closure of `k'((u))` is an algebraic closure of `k((t))`
(`laurentKummerMap_isIntegral`), and an automorphism over `k((t))` fixing `k'` and `u` fixes
`k'((u))` (`laurentSeries_ringHom_ext`). -/
theorem laurentKummerGaloisLift : LaurentKummerGaloisLiftStatement.{u} := by
  intro k k' _ _ _ _ _ n _ _ ψ hψ τ hτK hτc hτu
  let _ : Algebra (LaurentSeries k) (AlgebraicClosure (LaurentSeries k')) :=
    ((algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))).comp
      (laurentKummerMap k k' n)).toAlgebra
  have hint : Algebra.IsIntegral (LaurentSeries k) (AlgebraicClosure (LaurentSeries k')) :=
    ⟨(laurentKummerMap_isIntegral k k' n).trans _ _
      (algebraMap_isIntegral_iff.mpr inferInstance)⟩
  obtain ⟨α, hαψ'⟩ := exists_algEquiv_comp_eq_of_isSepClosure
    (K := endField k) (Ω := endGenericClosure k) (C := LaurentSeries k)
    (S := SeparableClosure (LaurentSeries k)) (Λb := AlgebraicClosure (LaurentSeries k'))
    (fun σ₀ => by
      obtain ⟨σ', rfl⟩ := (henselianCompletionGalois k).surjective σ₀
      exact ⟨σ', fun x => (completionRestriction_apply k σ' x).symm⟩)
    ψ hψ τ hτK
  obtain ⟨hconst, x_u, hx_u⟩ := exists_apply_eq_constant_and_variable k k' n
    (algebraMap (endField k) (AlgebraicClosure (endGenericClosure k)))
    (algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k'))) ψ hψ
  have hαΛ : ((α : AlgebraicClosure (LaurentSeries k') →+*
      AlgebraicClosure (LaurentSeries k')).comp
        (algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k')))) =
      algebraMap (LaurentSeries k') (AlgebraicClosure (LaurentSeries k')) := by
    refine laurentSeries_ringHom_ext k k' n (fun x => α.commutes x) (fun c => ?_) ?_
    · obtain ⟨x, hx⟩ := hconst c
      change α _ = _
      rw [← hx, hαψ', hτc x c hx]
    · change α _ = _
      rw [← hx_u, hαψ', hτu x_u hx_u]
  exact ⟨α.toRingEquiv, fun y => RingHom.congr_fun hαΛ y, hαψ'⟩

end Lift

end Langlands.Henniart.Laumon
