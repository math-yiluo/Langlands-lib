import Langlands.Endoscopy.Rigid.Gerbe
import Langlands.GaloisCohomology.Global.BrauerSequence.RealComparison

/-!
# Galois groups and Brauer groups of archimedean fields

For a field `F` isomorphic to `ℝ` and a separable closure `K` of `F`, the field `K` is isomorphic
to `ℂ` over `F` (`complexEquiv`), and `Gal(K/F) = {1, c}` with `c` the transported complex
conjugation (`conj`, `conj_ne_one`, `eq_one_or_eq_conj`). For `F` isomorphic to `ℂ` the group
`Gal(K/F)` is trivial (`eq_one_of_complex`). In both cases `Gal(K/F)` is finite and discrete.

The class in `H²(Gal(K/F), Kˣ)` of a `2`-cocycle `z` vanishes exactly when the image in `ℂ` of
`z(c, c) z(1, 1)` is positive (`cohomologyπ_eq_zero_iff`). Hence the archimedean local invariant
of `Langlands.Endoscopy.Rigid.IsLocalInvariant` (nonzero classes have invariant `1/2`) is the sign
class of that number, and every local invariant `inv` with `IsLocalInvariant F K inv` is additive
and injective (`IsLocalInvariant.map_add`, `IsLocalInvariant.injective`).
-/

noncomputable section

universe u

namespace Langlands.Endoscopy.Rigid

open CategoryTheory Langlands.ProfiniteCohomology Langlands.GaloisCohomology
open Langlands.ClassFieldTheory.Local

namespace ArchimedeanGalois

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

section Complex

/-- A field isomorphic to `ℂ` is algebraically closed. -/
theorem isAlgClosed_of_complex (e : F ≃+* ℂ) : IsAlgClosed F := by
  refine IsAlgClosed.of_exists_root F fun p _ hirr => ?_
  obtain ⟨z, hz⟩ := Complex.exists_root (f := p.map e.toRingHom)
    (by rw [Polynomial.degree_map]; exact Polynomial.degree_pos_of_irreducible hirr)
  refine ⟨e.symm z, e.injective ?_⟩
  rw [map_zero, ← hz, Polynomial.eval_map]
  conv_rhs => rw [← e.apply_symm_apply z]
  exact (Polynomial.eval₂_at_apply e.toRingHom (e.symm z)).symm

/-- For `F` isomorphic to `ℂ`, the Galois group of a separable closure of `F` is trivial. -/
theorem eq_one_of_complex (e : F ≃+* ℂ) (σ : K ≃ₐ[F] K) : σ = 1 := by
  have := isAlgClosed_of_complex e
  ext x
  obtain ⟨y, rfl⟩ := IsSepClosed.algebraMap_surjective F K x
  rw [AlgEquiv.commutes, AlgEquiv.one_apply]

/-- For `F` isomorphic to `ℂ`, the Galois group of a separable closure of `F` is finite. -/
theorem finite_of_complex (e : F ≃+* ℂ) : Finite (K ≃ₐ[F] K) := by
  have : Subsingleton (K ≃ₐ[F] K) :=
    ⟨fun σ τ => (eq_one_of_complex e σ).trans (eq_one_of_complex e τ).symm⟩
  infer_instance

end Complex

section Real

/-- `ℂ` as an `F`-algebra through `e : F ≃+* ℝ`. -/
abbrev complexAlgebra (e : F ≃+* ℝ) : Algebra F ℂ :=
  ((algebraMap ℝ ℂ).comp e.toRingHom).toAlgebra

/-- A separable closure of a field isomorphic to `ℝ` is algebraically closed. -/
theorem isAlgClosed_of_real (e : F ≃+* ℝ) : IsAlgClosed K := by
  have : CharZero F := e.toRingHom.charZero
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have : IsSepClosed K := IsSepClosure.sep_closed F
  exact IsSepClosed.isAlgClosed_of_perfectField K

/-- An `F`-embedding of `K` into `ℂ`, for `ℂ` an `F`-algebra through `e : F ≃+* ℝ`. It is
bijective (`toComplex_surjective`). -/
def toComplex (e : F ≃+* ℝ) : K →+* ℂ :=
  letI := complexAlgebra e
  (IsAlgClosed.lift : K →ₐ[F] ℂ).toRingHom

/-- `toComplex e` extends `e`. -/
theorem toComplex_algebraMap (e : F ≃+* ℝ) (x : F) :
    toComplex (K := K) e (algebraMap F K x) = (e x : ℂ) :=
  letI := complexAlgebra e
  (IsAlgClosed.lift : K →ₐ[F] ℂ).commutes x

/-- `toComplex e` is onto: its image contains `ℝ` and a square root of `-1`. -/
theorem toComplex_surjective (e : F ≃+* ℝ) : Function.Surjective (toComplex (K := K) e) := by
  have := isAlgClosed_of_real (K := K) e
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) zero_lt_two
  have hr2 : toComplex e r ^ 2 = Complex.I ^ 2 := by
    rw [Complex.I_sq, ← map_pow, hr, map_neg, map_one]
  obtain ⟨j, hj⟩ : ∃ j, toComplex (K := K) e j = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hr2 with h | h
    · exact ⟨r, h⟩
    · exact ⟨-r, by rw [map_neg, h, neg_neg]⟩
  intro z
  refine ⟨algebraMap F K (e.symm z.re) + algebraMap F K (e.symm z.im) * j, ?_⟩
  rw [map_add, map_mul, toComplex_algebraMap, toComplex_algebraMap, hj, e.apply_symm_apply,
    e.apply_symm_apply, Complex.re_add_im]

/-- `toComplex e` as a ring isomorphism `K ≃+* ℂ`. -/
def complexEquiv (e : F ≃+* ℝ) : K ≃+* ℂ :=
  RingEquiv.ofBijective (toComplex e) ⟨RingHom.injective (toComplex (K := K) e), toComplex_surjective e⟩

/-- `complexEquiv e` is `toComplex e`. -/
theorem complexEquiv_apply (e : F ≃+* ℝ) (x : K) : complexEquiv (K := K) e x = toComplex e x :=
  rfl

/-- Every element of `Gal(K/F)` becomes the identity or complex conjugation in `ℂ`. -/
theorem toComplex_comp_eq (e : F ≃+* ℝ) (σ : K ≃ₐ[F] K) :
    (∀ x, toComplex e (σ x) = toComplex e x) ∨
      ∀ x, toComplex e (σ x) = starRingEnd ℂ (toComplex e x) := by
  set g := complexEquiv (K := K) e
  let f : ℂ →ₐ[ℝ] ℂ :=
    { toRingHom := (g.toRingHom.comp (σ : K →+* K)).comp g.symm.toRingHom
      commutes' := fun r => by
        change g (σ (g.symm (r : ℂ))) = (r : ℂ)
        have h1 : g.symm (r : ℂ) = algebraMap F K (e.symm r) := by
          rw [RingEquiv.symm_apply_eq, complexEquiv_apply, toComplex_algebraMap,
            e.apply_symm_apply]
        rw [h1, AlgEquiv.commutes, complexEquiv_apply, toComplex_algebraMap, e.apply_symm_apply] }
  have hfe : ∀ x, toComplex e (σ x) = f (toComplex e x) := fun x => by
    change _ = g (σ (g.symm (g x)))
    rw [RingEquiv.symm_apply_apply]
    rfl
  rcases Complex.real_algHom_eq_id_or_conj f with h | h
  · left
    intro x
    rw [hfe, h]
    rfl
  · right
    intro x
    rw [hfe, h]
    rfl

/-- Complex conjugation transported to `K` along `complexEquiv e`; it fixes `F`. -/
def conj (e : F ≃+* ℝ) : K ≃ₐ[F] K :=
  { ((complexEquiv e).trans (starRingAut (R := ℂ))).trans (complexEquiv e).symm with
    commutes' := fun x => by
      change (complexEquiv (K := K) e).symm
        (starRingEnd ℂ (toComplex (K := K) e (algebraMap F K x))) = _
      rw [toComplex_algebraMap (K := K) e x, Complex.conj_ofReal, RingEquiv.symm_apply_eq,
        complexEquiv_apply, toComplex_algebraMap] }

/-- `conj e` becomes complex conjugation in `ℂ`. -/
theorem toComplex_conj (e : F ≃+* ℝ) (x : K) :
    toComplex e (conj e x) = starRingEnd ℂ (toComplex e x) := by
  change complexEquiv (K := K) e ((complexEquiv (K := K) e).symm _) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- `conj e` is not the identity. -/
theorem conj_ne_one (e : F ≃+* ℝ) : conj (K := K) e ≠ 1 := by
  intro h
  obtain ⟨x, hx⟩ := toComplex_surjective (K := K) e Complex.I
  have := toComplex_conj e x
  rw [h, AlgEquiv.one_apply, hx, Complex.conj_I] at this
  exact absurd (congrArg Complex.im this) (by norm_num)

/-- `Gal(K/F) = {1, conj e}`. -/
theorem eq_one_or_eq_conj (e : F ≃+* ℝ) (σ : K ≃ₐ[F] K) : σ = 1 ∨ σ = conj e := by
  rcases toComplex_comp_eq e σ with h | h
  · left
    exact AlgEquiv.ext fun x => (toComplex e).injective (h x)
  · right
    exact AlgEquiv.ext fun x => (toComplex e).injective ((h x).trans (toComplex_conj e x).symm)

/-- `conj e` is an involution. -/
theorem conj_mul_self (e : F ≃+* ℝ) : conj (K := K) e * conj e = 1 :=
  OrderTwo.mul_self_eq_one (eq_one_or_eq_conj e) (conj_ne_one e)

/-- For `F` isomorphic to `ℝ`, the Galois group of a separable closure of `F` is finite. -/
theorem finite_of_real (e : F ≃+* ℝ) : Finite (K ≃ₐ[F] K) := by
  classical
  refine Finite.of_injective (fun σ : K ≃ₐ[F] K => decide (σ = 1)) fun σ τ h => ?_
  rcases eq_one_or_eq_conj e σ with rfl | rfl <;>
    rcases eq_one_or_eq_conj e τ with rfl | rfl <;> simp_all [conj_ne_one e]

/-- For `F` isomorphic to `ℝ` or `ℂ`, the Galois group of a separable closure of `F` is finite. -/
theorem finite_of_archimedean (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) :
    Finite (K ≃ₐ[F] K) := by
  rcases hF with hF | hF
  · obtain ⟨e⟩ := hF
    exact finite_of_real e
  · obtain ⟨e⟩ := hF
    exact finite_of_complex e

/-- For `F` isomorphic to `ℝ` or `ℂ`, the Krull topology on `Gal(K/F)` is discrete. -/
theorem discreteTopology_of_archimedean (hF : Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ)) :
    DiscreteTopology (K ≃ₐ[F] K) := by
  have := finite_of_archimedean (K := K) hF
  infer_instance

/-- `conj e` inverts the roots of unity of `K`. -/
theorem conj_apply_of_pow_eq_one (e : F ≃+* ℝ) {ζ : K} {k : ℕ} (hk : 0 < k) (hζ : ζ ^ k = 1) :
    conj e ζ = ζ⁻¹ := by
  apply (toComplex (K := K) e).injective
  rw [toComplex_conj, map_inv₀]
  have hz : toComplex e ζ ^ k = 1 := by rw [← map_pow, hζ, map_one]
  have hn : ‖toComplex e ζ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hz hk.ne'
  have hmul : toComplex e ζ * starRingEnd ℂ (toComplex e ζ) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
    norm_num
  exact eq_inv_of_mul_eq_one_right hmul

/-- `-1` is not a norm `x · c(x)`. -/
theorem mul_conj_ne_neg_one (e : F ≃+* ℝ) (x : K) : x * conj e x ≠ -1 := by
  intro h
  have he := congrArg (toComplex (K := K) e) h
  rw [map_mul, map_neg, map_one, toComplex_conj, Complex.mul_conj] at he
  have hre := congrArg Complex.re he
  rw [Complex.ofReal_re, Complex.neg_re, Complex.one_re] at hre
  linarith [Complex.normSq_nonneg (toComplex e x)]

/-- A unit of `K` fixed by `conj e` is a norm `m · c(m)` exactly when its image in `ℂ` is
positive. -/
theorem exists_mul_conj_iff (e : F ≃+* ℝ) (x : Kˣ) (hx : conj e (x : K) = x) :
    (∃ m : Kˣ, (x : K) = m * conj e (m : K)) ↔ 0 < (toComplex e (x : K)).re := by
  have hreal : (toComplex e (x : K)).im = 0 := by
    have h := toComplex_conj e (x : K)
    rw [hx] at h
    have := congrArg Complex.im h
    rw [Complex.conj_im] at this
    linarith
  constructor
  · rintro ⟨m, hm⟩
    rw [hm, map_mul, toComplex_conj, Complex.mul_conj]
    have hm0 : toComplex e (m : K) ≠ 0 := (map_ne_zero _).2 m.ne_zero
    rw [Complex.ofReal_re]
    exact Complex.normSq_pos.2 hm0
  · intro hpos
    obtain ⟨s, hs⟩ := toComplex_surjective (K := K) e (Real.sqrt (toComplex e (x : K)).re)
    have hs0 : s ≠ 0 := by
      rintro rfl
      rw [map_zero] at hs
      have := congrArg Complex.re hs
      rw [Complex.zero_re, Complex.ofReal_re] at this
      exact absurd this.symm (Real.sqrt_pos.2 hpos).ne'
    refine ⟨Units.mk0 s hs0, (toComplex e).injective ?_⟩
    rw [Units.val_mk0, map_mul, toComplex_conj, hs, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hpos.le]
    exact Complex.ext rfl (by rw [hreal, Complex.ofReal_im])

end Real

section Brauer

/-- The value `z(c, c) z(1, 1) ∈ ℂ` of a `2`-cocycle of `Kˣ`, `c = conj e`. -/
def cocycleValue (e : F ≃+* ℝ) (z : cocycles (unitsModule F K) 2) : ℂ :=
  toComplex e ((Additive.toMul (cochainOf _ (cocycleι _ 2 z) ![conj e, conj e] +
    cochainOf _ (cocycleι _ 2 z) ![1, 1]) : Kˣ) : K)

/-- `cocycleValue` is multiplicative in the cocycle. -/
theorem cocycleValue_add (e : F ≃+* ℝ) (z z' : cocycles (unitsModule F K) 2) :
    cocycleValue e (z + z') = cocycleValue e z * cocycleValue e z' := by
  unfold cocycleValue
  rw [map_add, cochainOf_add, Pi.add_apply, Pi.add_apply, add_add_add_comm, ← map_mul]
  rfl

/-- `cocycleValue` is nonzero. -/
theorem cocycleValue_ne_zero (e : F ≃+* ℝ) (z : cocycles (unitsModule F K) 2) :
    cocycleValue e z ≠ 0 :=
  (map_ne_zero _).2 (Units.ne_zero _)

/-- `z(c, c) z(1, 1)` is fixed by `conj e`. -/
theorem conj_cocycleValue_unit (e : F ≃+* ℝ) (z : cocycles (unitsModule F K) 2) :
    conj e ((Additive.toMul (cochainOf _ (cocycleι _ 2 z) ![conj e, conj e] +
      cochainOf _ (cocycleι _ 2 z) ![1, 1]) : Kˣ) : K) =
      ((Additive.toMul (cochainOf _ (cocycleι _ 2 z) ![conj e, conj e] +
        cochainOf _ (cocycleι _ 2 z) ![1, 1]) : Kˣ) : K) := by
  have := discreteTopology_of_archimedean (K := K) (Or.inl ⟨e⟩)
  set A := unitsModule F K
  have hfix := fixed_cochainOf_add A (conj_mul_self e) z
  exact congrArg (fun t : A => ((Additive.toMul t : Kˣ) : K)) hfix

/-- `cocycleValue` is real. -/
theorem cocycleValue_im (e : F ≃+* ℝ) (z : cocycles (unitsModule F K) 2) :
    (cocycleValue e z).im = 0 := by
  have h := toComplex_conj e ((Additive.toMul (cochainOf _ (cocycleι _ 2 z) ![conj e, conj e] +
      cochainOf _ (cocycleι _ 2 z) ![1, 1]) : Kˣ) : K)
  rw [conj_cocycleValue_unit] at h
  exact Complex.conj_eq_iff_im.1 h.symm

/-- The class of a `2`-cocycle `z` of `Kˣ` vanishes exactly when `z(c, c) z(1, 1)` has positive
image in `ℂ`. -/
theorem cohomologyπ_eq_zero_iff (e : F ≃+* ℝ) (z : cocycles (unitsModule F K) 2) :
    cohomologyπ (unitsModule F K) 2 z = 0 ↔ 0 < (cocycleValue e z).re := by
  have := discreteTopology_of_archimedean (K := K) (Or.inl ⟨e⟩)
  set A := unitsModule F K
  set y : A := cochainOf A (cocycleι A 2 z) ![conj e, conj e] + cochainOf A (cocycleι A 2 z) ![1, 1]
    with hy
  rw [cohomologyπ_two_eq_zero_iff_of_orderTwo A (eq_one_or_eq_conj e) (conj_ne_one e) z,
    cocycleValue, ← exists_mul_conj_iff e (Additive.toMul y) (conj_cocycleValue_unit e z)]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨Additive.toMul m, congrArg (fun t : A => ((Additive.toMul t : Kˣ) : K)) hm⟩
  · rintro ⟨m, hm⟩
    refine ⟨Additive.ofMul m, ?_⟩
    apply Additive.toMul.injective
    apply Units.ext
    exact hm

/-- For `F` isomorphic to `ℂ`, `H²(Gal(K/F), Kˣ)` is zero. -/
theorem subsingleton_of_complex (e : F ≃+* ℂ) :
    Subsingleton (cohomology (unitsModule F K) 2) := by
  have : DiscreteTopology (K ≃ₐ[F] K) := discreteTopology_of_archimedean (Or.inr ⟨e⟩)
  refine ⟨fun y y' => ?_⟩
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective _ 2 y
  obtain ⟨z', rfl⟩ := cohomologyπ_surjective _ 2 y'
  rw [cohomologyπ_two_eq_zero_of_forall_eq_one _ (eq_one_of_complex e),
    cohomologyπ_two_eq_zero_of_forall_eq_one _ (eq_one_of_complex e)]

/-- The archimedean invariant of `IsLocalInvariant` (nonzero classes have invariant `1/2`) is the
sign class of `cocycleValue`. -/
theorem archimedeanInvariant_cohomologyπ (e : F ≃+* ℝ) (z : cocycles (unitsModule F K) 2) :
    (fun y : cohomology (unitsModule F K) 2 => by
        classical exact if y = 0 then 0 else rationalClass (1 / 2))
      (cohomologyπ _ 2 z) =
      Langlands.ClassFieldTheory.Global.Reciprocity.signClass (cocycleValue e z) := by
  classical
  have hiff := cohomologyπ_eq_zero_iff e z
  have hne : (cocycleValue e z).re ≠ 0 := fun h0 =>
    cocycleValue_ne_zero e z (Complex.ext h0 (cocycleValue_im e z))
  unfold Langlands.ClassFieldTheory.Global.Reciprocity.signClass
  by_cases h : cohomologyπ (unitsModule F K) 2 z = 0
  · simp only [h, ↓reduceIte, not_lt.2 (hiff.1 h).le]
  · simp only [h, ↓reduceIte, lt_of_le_of_ne (not_lt.1 (fun hp => h (hiff.2 hp))) hne]

end Brauer

end ArchimedeanGalois

open ArchimedeanGalois

namespace IsLocalInvariant

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- A local invariant is additive: for `F` nonarchimedean it is the local invariant isomorphism,
and for `F ≅ ℝ` it is the sign class of `z(c, c) z(1, 1)`, multiplicative in the cocycle. -/
theorem map_add {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (x y : cohomology (unitsModule F K) 2) :
    inv (x + y) = inv x + inv y := by
  cases hinv with
  | nonarchimedean v t hF h0 => exact _root_.map_add _ x y
  | archimedean hF =>
    rcases hF with hF | hF
    · obtain ⟨e⟩ := hF
      obtain ⟨z, rfl⟩ := cohomologyπ_surjective _ 2 x
      obtain ⟨z', rfl⟩ := cohomologyπ_surjective _ 2 y
      rw [← _root_.map_add, archimedeanInvariant_cohomologyπ e, archimedeanInvariant_cohomologyπ e,
        archimedeanInvariant_cohomologyπ e, cocycleValue_add]
      exact Langlands.ClassFieldTheory.Global.Reciprocity.signClass_mul (cocycleValue_im e z)
        (cocycleValue_im e z') (cocycleValue_ne_zero e z) (cocycleValue_ne_zero e z')
    · obtain ⟨e⟩ := hF
      have := subsingleton_of_complex (K := K) e
      rw [Subsingleton.elim x 0, Subsingleton.elim y 0, add_zero]
      simp

/-- A local invariant as an additive homomorphism. -/
def toAddMonoidHom {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) : cohomology (unitsModule F K) 2 →+ RationalModIntegers :=
  AddMonoidHom.mk' inv hinv.map_add

/-- `toAddMonoidHom` is the local invariant itself. -/
theorem toAddMonoidHom_apply {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (x : cohomology (unitsModule F K) 2) :
    hinv.toAddMonoidHom x = inv x :=
  rfl

/-- A local invariant vanishes only at `0`. -/
theorem eq_zero_iff {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) (x : cohomology (unitsModule F K) 2) :
    inv x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    cases hinv with
    | nonarchimedean v t hF h0 => exact (AddEquiv.map_eq_zero_iff _).1 hx
    | archimedean hF =>
      classical
      by_contra h
      simp only [h, ↓reduceIte] at hx
      exact Langlands.ClassFieldTheory.Global.rationalClass_half_ne_zero hx
  · rintro rfl
    exact hinv.toAddMonoidHom.map_zero

/-- A local invariant is injective; for `F ≅ ℝ` or `ℂ` this says that `H²(Gal(K/F), Kˣ)` has at
most two elements. -/
theorem injective {inv : cohomology (unitsModule F K) 2 → RationalModIntegers}
    (hinv : IsLocalInvariant F K inv) : Function.Injective inv := by
  intro x y h
  rw [← sub_eq_zero, ← hinv.eq_zero_iff, ← toAddMonoidHom_apply hinv, _root_.map_sub,
    toAddMonoidHom_apply, toAddMonoidHom_apply, h, sub_self]

end IsLocalInvariant

end Langlands.Endoscopy.Rigid
