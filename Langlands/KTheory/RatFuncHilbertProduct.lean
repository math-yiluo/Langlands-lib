import Langlands.Global.RatFuncPlaceClassification
import Langlands.KTheory.FunctionFieldHilbertTame
import Langlands.KTheory.FunctionFieldHilbertProductCore
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Basic

/-!
# Hilbert reciprocity for the rational variable over `k(X)`

For a finite field `k` and `n` with a primitive `n`-th root of unity in `k(X)`, the product
over all places `v` of `k(X)` of the local Hilbert symbols `(c, X)_v` is one. Each local
symbol is computed from the tame formula: its reduction is the inverse tame symbol raised
to `(|κ_v| - 1) / n`. The product is multiplicative in `c`, so it suffices to treat the
constants, the variable `X` and the monic irreducible polynomials `P ≠ X`. In each case the
symbol is nontrivial only at the zero of `X`, at infinity, and at the zero of `P`; the norm
from the residue field `k[X]/(P)` to `k` turns the factor at `P` into a power of an element
of `k`, and the three factors cancel.
-/

noncomputable section

universe u

open Polynomial IsDedekindDomain IsLocalRing ValuativeRel Langlands.Global AlgebraicCurve

open scoped Classical

namespace Langlands.KTheory

variable {k : Type u} [Field k] [Finite k] {n : ℕ} [NeZero n]

section General

variable {F : Type u} [Field F] [Algebra k F] [Algebra (RatFunc k) F]
  [IsScalarTower k (RatFunc k) F] [FunctionField k F]

/-- The local symbol is multiplicative in its first entry. -/
theorem curvePlaceHilbertSymbol_mul_left (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a a' b : Fˣ) :
    curvePlaceHilbertSymbol hζ v (a * a') b =
      curvePlaceHilbertSymbol hζ v a b * curvePlaceHilbertSymbol hζ v a' b := by
  simp only [curvePlaceHilbertSymbol, map_mul, hilbertNormResidue_mul_left]

omit [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F] in
/-- Constants have order zero at every place. -/
theorem ord_algebraMap_units (v : AlgebraicCurve.Place k F) (u : kˣ) :
    v.ord (algebraMap k F (u : k)) = 0 :=
  v.ord_coe_unit (Units.map (algebraMap k v.toValuationSubring : k →* v.toValuationSubring) u)

omit [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F] in
/-- The tame symbol times the residue of `y` is one when Milnor's signed quotient times `y`
is congruent to one modulo the maximal ideal. -/
theorem curvePlaceTameSymbol_mul_residue_eq_one (v : AlgebraicCurve.Place k F) (a b : Fˣ)
    (y : v.toValuationSubring) (i j : ℤ) (hi : v.ord (a : F) = i) (hj : v.ord (b : F) = j)
    (h : v.adicValuation
      ((-1 : F) ^ (i * j) * (a : F) ^ j * (b : F) ^ (-i) * (y : F) - 1) < 1) :
    (curvePlaceTameSymbol v a b : v.ResidueField) * residue v.toValuationSubring y = 1 := by
  subst hi hj
  rw [coe_curvePlaceTameSymbol, ← map_mul, ← map_one (residue v.toValuationSubring),
    ← sub_eq_zero, ← map_sub, residue_eq_zero_iff,
    AlgebraicCurve.Place.mem_maximalIdeal_iff_adicValuation_lt_one]
  exact h

omit [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F] in
/-- The case of `curvePlaceTameSymbol_mul_residue_eq_one` with `y` a constant. -/
theorem curvePlaceTameSymbol_mul_algebraMap_eq_one (v : AlgebraicCurve.Place k F) (a b : Fˣ)
    (t : k) (i j : ℤ) (hi : v.ord (a : F) = i) (hj : v.ord (b : F) = j)
    (h : v.adicValuation
      ((-1 : F) ^ (i * j) * (a : F) ^ j * (b : F) ^ (-i) * algebraMap k F t - 1) < 1) :
    (curvePlaceTameSymbol v a b : v.ResidueField) * algebraMap k v.ResidueField t = 1 :=
  curvePlaceTameSymbol_mul_residue_eq_one v a b (algebraMap k v.toValuationSubring t) i j hi hj h

omit [Finite k] [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] [FunctionField k F] in
/-- If both entries have order zero, the tame symbol is one. -/
theorem curvePlaceTameSymbol_eq_one_of_ord (v : AlgebraicCurve.Place k F) (a b : Fˣ)
    (ha : v.ord (a : F) = 0) (hb : v.ord (b : F) = 0) : curvePlaceTameSymbol v a b = 1 := by
  apply Units.ext
  rw [Units.val_one, curvePlaceTameSymbol_eq_residue v a b 1 (by rw [ha, hb]; simp), map_one]

/-- The local symbol is the image of a root of unity `z` of `k` when the reduction of `z` is
the power `(|κ_v| - 1) / n` of the inverse tame symbol. -/
theorem curvePlaceHilbertSymbol_eq_restrict (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a b : Fˣ) (z : rootsOfUnity n k) (y : v.ResidueField)
    (hy : (curvePlaceTameSymbol v a b : v.ResidueField) * y = 1)
    (hz : algebraMap k v.ResidueField ((z : kˣ) : k) =
      y ^ ((Nat.card v.ResidueField - 1) / n)) :
    curvePlaceHilbertSymbol hζ v a b = restrictRootsOfUnity (algebraMap k F) n z := by
  apply (rootsOfUnityEquivOfPrimitiveRoots
    (algebraMap F (curvePlaceCompletion v)).injective hζ).injective
  apply rootsOfUnityReduction_injective (curvePlaceCompletionResidueField_natCast_ne_zero hζ v)
  have hf := (functionFieldHilbert_tame hζ a b).1 v
  dsimp only at hf
  rw [hf]
  apply Units.ext
  have hinv : (((curvePlaceTameSymbol v a b)⁻¹ : v.ResidueFieldˣ) : v.ResidueField) = y := by
    rw [Units.val_inv_eq_inv_val]
    exact inv_eq_of_mul_eq_one_right hy
  change curvePlaceValuativeResidueEquiv v
      (((curvePlaceTameSymbol v a b)⁻¹ ^ ((Nat.card v.ResidueField - 1) / n) :
        v.ResidueFieldˣ) : v.ResidueField) =
    residue 𝒪[curvePlaceCompletion v] (rootOfUnityIntegerUnit (rootsOfUnityEquivOfPrimitiveRoots
      (algebraMap F (curvePlaceCompletion v)).injective hζ
        (restrictRootsOfUnity (algebraMap k F) n z)) : 𝒪[curvePlaceCompletion v])
  rw [Units.val_pow_eq_pow_val, hinv, ← hz]
  change curvePlaceValuativeResidueEquiv v
      (residue v.toValuationSubring (algebraMap k v.toValuationSubring ((z : kˣ) : k))) = _
  rw [curvePlaceValuativeResidueEquiv_residue]
  congr 1

/-- If both entries have order zero, the local symbol is one. -/
theorem curvePlaceHilbertSymbol_eq_one_of_ord (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (a b : Fˣ) (ha : v.ord (a : F) = 0)
    (hb : v.ord (b : F) = 0) : curvePlaceHilbertSymbol hζ v a b = 1 :=
  (curvePlaceHilbertSymbol_eq_restrict hζ v a b 1 1
    (by rw [curvePlaceTameSymbol_eq_one_of_ord v a b ha hb, Units.val_one, mul_one])
    (by simp)).trans (map_one _)

/-- For `n ∣ q - 1`, the power map `t ↦ t ^ ((q - 1) / n)` from `kˣ` to the `n`-th roots of
unity of `k`. -/
def unitsPowRootsOfUnity (hn : n ∣ Nat.card k - 1) : kˣ →* rootsOfUnity n k :=
  (powMonoidHom ((Nat.card k - 1) / n)).codRestrict (rootsOfUnity n k) fun t => by
    rw [mem_rootsOfUnity, powMonoidHom_apply, ← pow_mul, Nat.div_mul_cancel hn,
      ← Nat.card_units k, pow_card_eq_one']

omit [Finite k] [NeZero n] in
@[simp]
theorem coe_unitsPowRootsOfUnity (hn : n ∣ Nat.card k - 1) (t : kˣ) :
    (unitsPowRootsOfUnity hn t : kˣ) = t ^ ((Nat.card k - 1) / n) :=
  rfl

/-- At a place whose residue field has `q` elements, the local symbol is the power
`(q - 1) / n` of the constant `t` whose residue is the inverse tame symbol. -/
theorem curvePlaceHilbertSymbol_eq_of_card (hζ : (primitiveRoots n F).Nonempty)
    (v : AlgebraicCurve.Place k F) (hv : Nat.card v.ResidueField = Nat.card k)
    (hn : n ∣ Nat.card k - 1) (a b : Fˣ) (t : kˣ)
    (h : (curvePlaceTameSymbol v a b : v.ResidueField) *
      algebraMap k v.ResidueField (t : k) = 1) :
    curvePlaceHilbertSymbol hζ v a b =
      restrictRootsOfUnity (algebraMap k F) n (unitsPowRootsOfUnity hn t) := by
  refine curvePlaceHilbertSymbol_eq_restrict hζ v a b _ _ h ?_
  rw [coe_unitsPowRootsOfUnity, Units.val_pow_eq_pow_val, map_pow, hv]

end General

section Rational

/-- A nonzero polynomial as a unit of `k(X)`. -/
def ratFuncPolyUnit {p : k[X]} (hp : p ≠ 0) : (RatFunc k)ˣ :=
  Units.mk0 (algebraMap k[X] (RatFunc k) p)
    ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp)

omit [Finite k] in
@[simp]
theorem coe_ratFuncPolyUnit {p : k[X]} (hp : p ≠ 0) :
    (ratFuncPolyUnit hp : RatFunc k) = algebraMap k[X] (RatFunc k) p :=
  rfl

omit [Finite k] in
theorem ratFuncPolyUnit_mul {p q : k[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    ratFuncPolyUnit (mul_ne_zero hp hq) = ratFuncPolyUnit hp * ratFuncPolyUnit hq :=
  Units.ext (map_mul _ p q)

omit [Finite k] in
theorem ratFuncPolyUnit_C {r : k} (hr : C r ≠ 0) :
    ratFuncPolyUnit hr = Units.map (algebraMap k (RatFunc k) : k →* RatFunc k)
      (Units.mk0 r fun h => hr (by rw [h, map_zero])) := by
  apply Units.ext
  rw [coe_ratFuncPolyUnit, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C]
  rfl

variable (k) in
/-- The place of `k(X)` at which `X` vanishes. -/
abbrev ratFuncZeroPlace : AlgebraicCurve.Place k (RatFunc k) :=
  RationalFunctionField.finitePlace k (irreducible_X (R := k))

omit [Finite k] in
/-- A height-one prime of `k[X]` different from the prime of an irreducible `P` does not
contain `P`. -/
theorem notMem_of_ne_heightOneSpectrumOfIrreducible {P : k[X]} (hP : Irreducible P)
    (w : HeightOneSpectrum k[X])
    (hw : w ≠ RationalFunctionField.heightOneSpectrumOfIrreducible k hP) : P ∉ w.asIdeal := by
  intro h
  apply hw
  apply HeightOneSpectrum.ext
  exact ((PrincipalIdealRing.isMaximal_of_irreducible hP).eq_of_le w.isPrime.ne_top
    ((Ideal.span_singleton_le_iff_mem _).mpr h)).symm

omit [Finite k] in
theorem ord_finitePlace_self {P : k[X]} (hP : Irreducible P) :
    (RationalFunctionField.finitePlace k hP).ord (algebraMap k[X] (RatFunc k) P) = 1 :=
  ord_ofHeightOneSpectrum_generator _ hP.ne_zero rfl

omit [Finite k] in
theorem ord_finitePlace_eq_zero {P q : k[X]} (hP : Irreducible P) (hq : ¬ P ∣ q) :
    (RationalFunctionField.finitePlace k hP).ord (algebraMap k[X] (RatFunc k) q) = 0 :=
  ord_ofHeightOneSpectrum_eq_zero _ (by
    rw [RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal, Ideal.mem_span_singleton]
    exact hq)

omit [Finite k] in
theorem ord_ratFuncZeroPlace_X : (ratFuncZeroPlace k).ord (RatFunc.X : RatFunc k) = 1 := by
  rw [← RatFunc.algebraMap_X]
  exact ord_finitePlace_self irreducible_X

omit [Finite k] in
theorem ord_ratFuncInfinitePlace_X :
    (ratFuncInfinitePlace k).ord (RatFunc.X : RatFunc k) = -1 := by
  rw [ord_ratFuncInfinitePlace RatFunc.X_ne_zero, RatFunc.intDegree_X]

omit [Finite k] in
theorem ord_ratFuncInfinitePlace_polynomial {p : k[X]} (hp : p ≠ 0) :
    (ratFuncInfinitePlace k).ord (algebraMap k[X] (RatFunc k) p) = -p.natDegree := by
  rw [ord_ratFuncInfinitePlace
    ((map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp),
    RatFunc.intDegree_polynomial]

omit [Finite k] in
/-- `X` has order zero at the place of every height-one prime other than `(X)`. -/
theorem ord_ofHeightOneSpectrum_X {w : HeightOneSpectrum k[X]}
    (hw : w ≠ RationalFunctionField.heightOneSpectrumOfIrreducible k (irreducible_X (R := k))) :
    (AlgebraicCurve.Place.ofHeightOneSpectrum (K := k) (F := RatFunc k) w).ord
      (RatFunc.X : RatFunc k) = 0 := by
  rw [← RatFunc.algebraMap_X]
  exact ord_ofHeightOneSpectrum_eq_zero w (notMem_of_ne_heightOneSpectrumOfIrreducible _ w hw)

theorem natCard_ratFuncZeroPlace_residueField :
    Nat.card (ratFuncZeroPlace k).ResidueField = Nat.card k := by
  have h := natCard_finitePlace_residueField (k := k) (irreducible_X (R := k))
  rw [natDegree_X, pow_one] at h
  exact h

omit [Finite k] in
theorem ratFuncZeroPlace_ne_ratFuncInfinitePlace : ratFuncZeroPlace k ≠ ratFuncInfinitePlace k :=
  ofHeightOneSpectrum_ne_ratFuncInfinitePlace _

/-- A primitive `n`-th root of unity in `k(X)` forces `n ∣ q - 1`. -/
theorem dvd_card_sub_one_of_ratFunc (hζ : (primitiveRoots n (RatFunc k)).Nonempty) :
    n ∣ Nat.card k - 1 := by
  have h := rootDegree_dvd_residueCard_sub_one
    (curvePlaceCompletionResidueField_natCast_ne_zero hζ (ratFuncZeroPlace k))
    (primitiveRoots_curvePlaceCompletion_nonempty hζ (ratFuncZeroPlace k))
  rwa [curvePlaceValuativeResidue_natCard, natCard_ratFuncZeroPlace_residueField] at h

omit [Finite k] in
/-- A quotient of a strictly lower degree polynomial by a nonzero one is in the maximal
ideal at infinity. -/
theorem inftyValuation_div_lt_one {p q : k[X]} (hq : q ≠ 0) (h : p.degree < q.degree) :
    RatFunc.inftyValuation k (algebraMap k[X] (RatFunc k) p / algebraMap k[X] (RatFunc k) q)
      < 1 := by
  rcases eq_or_ne p 0 with rfl | hp
  · rw [map_zero, zero_div, map_zero]
    exact zero_lt_one
  · have hp' : algebraMap k[X] (RatFunc k) p ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hp
    have hq' : algebraMap k[X] (RatFunc k) q ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hq
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero k (div_ne_zero hp' hq'),
      RatFunc.intDegree_div hp' hq', RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
      ← WithZero.exp_zero, WithZero.exp_lt_exp]
    have := natDegree_lt_natDegree hp h
    omega

/-- The support of `(a, X)_v` lies in `{(X), ∞}` when `a` has order zero at every finite
place other than `(X)`. -/
theorem mulSupport_subset_zero_infinite (hζ : (primitiveRoots n (RatFunc k)).Nonempty)
    (a : (RatFunc k)ˣ)
    (ha : ∀ w : HeightOneSpectrum k[X],
      w ≠ RationalFunctionField.heightOneSpectrumOfIrreducible k (irreducible_X (R := k)) →
      (AlgebraicCurve.Place.ofHeightOneSpectrum (K := k) (F := RatFunc k) w).ord
        (a : RatFunc k) = 0) :
    Function.mulSupport (fun v : AlgebraicCurve.Place k (RatFunc k) =>
      curvePlaceHilbertSymbol hζ v a (ratFuncXUnit k)) ⊆
      ↑({ratFuncZeroPlace k, ratFuncInfinitePlace k} :
        Finset (AlgebraicCurve.Place k (RatFunc k))) := by
  intro v hv
  rw [Function.mem_mulSupport] at hv
  rw [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases place_ratFunc_cases v with ⟨w, rfl⟩ | rfl
  · left
    by_contra hne
    have hw : w ≠ RationalFunctionField.heightOneSpectrumOfIrreducible k
        (irreducible_X (R := k)) := fun h => hne (by subst h; rfl)
    exact hv (curvePlaceHilbertSymbol_eq_one_of_ord hζ
      (AlgebraicCurve.Place.ofHeightOneSpectrum w) a (ratFuncXUnit k) (ha w hw)
      (ord_ofHeightOneSpectrum_X hw))
  · right; rfl

/-- The product formula for a constant first entry. -/
theorem finprod_ratFuncX_const (hζ : (primitiveRoots n (RatFunc k)).Nonempty) (u : kˣ) :
    ∏ᶠ v : AlgebraicCurve.Place k (RatFunc k), curvePlaceHilbertSymbol hζ v
      (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) u) (ratFuncXUnit k) = 1 := by
  have hn := dvd_card_sub_one_of_ratFunc hζ
  set a := Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) u with ha_def
  have hu : ∀ v : AlgebraicCurve.Place k (RatFunc k), v.ord (a : RatFunc k) = 0 :=
    fun v => ord_algebraMap_units v u
  have hu0 : (algebraMap k (RatFunc k) (u : k)) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap k (RatFunc k)).injective).mpr u.ne_zero
  have ha : (a : RatFunc k) = algebraMap k (RatFunc k) (u : k) := rfl
  have h0 : curvePlaceHilbertSymbol hζ (ratFuncZeroPlace k) a (ratFuncXUnit k) =
      restrictRootsOfUnity (algebraMap k (RatFunc k)) n (unitsPowRootsOfUnity hn u⁻¹) := by
    refine curvePlaceHilbertSymbol_eq_of_card hζ _ natCard_ratFuncZeroPlace_residueField hn
      _ _ _ (curvePlaceTameSymbol_mul_algebraMap_eq_one _ _ _ _ 0 1 (hu _)
        ord_ratFuncZeroPlace_X ?_)
    rw [show (-1 : RatFunc k) ^ ((0 : ℤ) * 1) * (a : RatFunc k) ^ (1 : ℤ) *
        ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) ^ (-(0 : ℤ)) *
        algebraMap k (RatFunc k) ((u⁻¹ : kˣ) : k) - 1 = 0 by
      rw [ha, Units.val_inv_eq_inv_val, map_inv₀]
      simp, map_zero]
    exact zero_lt_one
  have hI : curvePlaceHilbertSymbol hζ (ratFuncInfinitePlace k) a (ratFuncXUnit k) =
      restrictRootsOfUnity (algebraMap k (RatFunc k)) n (unitsPowRootsOfUnity hn u) := by
    refine curvePlaceHilbertSymbol_eq_of_card hζ _ natCard_ratFuncInfinitePlace_residueField
      hn _ _ _ (curvePlaceTameSymbol_mul_algebraMap_eq_one _ _ _ _ 0 (-1) (hu _)
        ord_ratFuncInfinitePlace_X ?_)
    rw [show (-1 : RatFunc k) ^ ((0 : ℤ) * -1) * (a : RatFunc k) ^ (-1 : ℤ) *
        ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) ^ (-(0 : ℤ)) *
        algebraMap k (RatFunc k) (u : k) - 1 = 0 by
      rw [ha]
      simp, map_zero]
    exact zero_lt_one
  rw [finprod_eq_prod_of_mulSupport_subset _
      (mulSupport_subset_zero_infinite hζ a fun w _ => hu _),
    Finset.prod_pair ratFuncZeroPlace_ne_ratFuncInfinitePlace, h0, hI, ← map_mul, ← map_mul,
    inv_mul_cancel, map_one, map_one]

/-- The product formula for the first entry `X`. -/
theorem finprod_ratFuncX_X (hζ : (primitiveRoots n (RatFunc k)).Nonempty) :
    ∏ᶠ v : AlgebraicCurve.Place k (RatFunc k),
      curvePlaceHilbertSymbol hζ v (ratFuncXUnit k) (ratFuncXUnit k) = 1 := by
  have hn := dvd_card_sub_one_of_ratFunc hζ
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hX : ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X := rfl
  have hX0' : (ratFuncZeroPlace k).ord ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) = 1 := by
    rw [hX]
    exact ord_ratFuncZeroPlace_X
  have hXI : (ratFuncInfinitePlace k).ord ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) = -1 := by
    rw [hX]
    exact ord_ratFuncInfinitePlace_X
  have h0 : curvePlaceHilbertSymbol hζ (ratFuncZeroPlace k) (ratFuncXUnit k)
      (ratFuncXUnit k) =
      restrictRootsOfUnity (algebraMap k (RatFunc k)) n (unitsPowRootsOfUnity hn (-1)) := by
    refine curvePlaceHilbertSymbol_eq_of_card hζ (ratFuncZeroPlace k)
      natCard_ratFuncZeroPlace_residueField hn (ratFuncXUnit k) (ratFuncXUnit k) (-1)
      (curvePlaceTameSymbol_mul_algebraMap_eq_one (ratFuncZeroPlace k) (ratFuncXUnit k)
        (ratFuncXUnit k) ((-1 : kˣ) : k) 1 1 hX0' hX0' ?_)
    rw [show (-1 : RatFunc k) ^ ((1 : ℤ) * 1) *
        ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) ^ (1 : ℤ) *
        ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) ^ (-(1 : ℤ)) *
        algebraMap k (RatFunc k) ((-1 : kˣ) : k) - 1 = 0 by
      rw [hX]
      simp [mul_inv_cancel₀ hX0], map_zero]
    exact zero_lt_one
  have hI : curvePlaceHilbertSymbol hζ (ratFuncInfinitePlace k) (ratFuncXUnit k)
      (ratFuncXUnit k) =
      restrictRootsOfUnity (algebraMap k (RatFunc k)) n (unitsPowRootsOfUnity hn (-1)) := by
    refine curvePlaceHilbertSymbol_eq_of_card hζ (ratFuncInfinitePlace k)
      natCard_ratFuncInfinitePlace_residueField hn (ratFuncXUnit k) (ratFuncXUnit k) (-1)
      (curvePlaceTameSymbol_mul_algebraMap_eq_one (ratFuncInfinitePlace k) (ratFuncXUnit k)
        (ratFuncXUnit k) ((-1 : kˣ) : k) (-1) (-1) hXI hXI ?_)
    rw [show (-1 : RatFunc k) ^ ((-1 : ℤ) * -1) *
        ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) ^ (-1 : ℤ) *
        ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) ^ (-(-1 : ℤ)) *
        algebraMap k (RatFunc k) ((-1 : kˣ) : k) - 1 = 0 by
      rw [hX]
      simp [inv_mul_cancel₀ hX0], map_zero]
    exact zero_lt_one
  have hsupp := mulSupport_subset_zero_infinite hζ (ratFuncXUnit k) fun w hw => by
    rw [hX]
    exact ord_ofHeightOneSpectrum_X hw
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_pair ratFuncZeroPlace_ne_ratFuncInfinitePlace, h0, hI, ← map_mul, ← map_mul,
    show (-1 : kˣ) * -1 = 1 by simp, map_one, map_one]

section Monic

variable {P : k[X]}

omit [Finite k] in
theorem not_X_dvd_of_monic_irreducible (hP : Irreducible P) (hm : P.Monic) (hPX : P ≠ X) :
    ¬ X ∣ P := fun h =>
  hPX (eq_of_monic_of_associated monic_X hm (irreducible_X.associated_of_dvd hP h)).symm

omit [Finite k] in
theorem not_dvd_X_of_monic_irreducible (hP : Irreducible P) (hm : P.Monic) (hPX : P ≠ X) :
    ¬ P ∣ X := fun h =>
  hPX (eq_of_monic_of_associated hm monic_X (hP.associated_of_dvd irreducible_X h))

omit [Finite k] in
theorem coeff_zero_ne_zero_of_monic_irreducible (hP : Irreducible P) (hm : P.Monic)
    (hPX : P ≠ X) : P.coeff 0 ≠ 0 := fun h =>
  not_X_dvd_of_monic_irreducible hP hm hPX (X_dvd_iff.mpr h)

/-- The residue field at an irreducible `P` is finite. -/
theorem finite_finitePlace_residueField_of_finite (hP : Irreducible P) :
    Finite (RationalFunctionField.finitePlace k hP).ResidueField :=
  have := finite_finitePlace_residueField hP
  Module.finite_of_finite k

omit [Finite k] in
/-- The norm to `k` of the residue of `X` at a monic irreducible `P` of degree `d` is
`(-1) ^ d * P(0)`. -/
theorem norm_residue_X_finitePlace (hP : Irreducible P) (hm : P.Monic) :
    Algebra.norm k (residue (RationalFunctionField.finitePlace k hP).toValuationSubring
      ⟨RatFunc.X, X_mem_ofHeightOneSpectrum _⟩) = (-1) ^ P.natDegree * P.coeff 0 := by
  let w := RationalFunctionField.heightOneSpectrumOfIrreducible k hP
  let e : AdjoinRoot P ≃ₐ[k] (RationalFunctionField.finitePlace k hP).ResidueField :=
    (Ideal.quotientEquivAlgOfEq k
      (RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal k hP).symm).trans
      (RationalFunctionField.residueFieldEquivOfHeightOneSpectrum k w)
  have he : e (AdjoinRoot.root P) =
      residue (RationalFunctionField.finitePlace k hP).toValuationSubring
        ⟨RatFunc.X, X_mem_ofHeightOneSpectrum _⟩ := by
    have h : e (AdjoinRoot.root P) =
        RationalFunctionField.residueOfHeightOneSpectrum k w X := rfl
    refine h.trans ?_
    rw [RationalFunctionField.residueOfHeightOneSpectrum_apply]
    congr 1
  have h1 : Algebra.norm k (AdjoinRoot.root P) = (-1) ^ P.natDegree * P.coeff 0 := by
    have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hP.ne_zero)
    rwa [AdjoinRoot.minpoly_powerBasis_gen_of_monic hm, AdjoinRoot.powerBasis_dim,
      AdjoinRoot.powerBasis_gen] at this
  rw [← he, Algebra.norm_eq_of_algEquiv]
  exact h1

omit [Finite k] in
theorem nat_div_mul_div {a b c : ℕ} (hb : b ∣ a) (hc : c ∣ b) (hb0 : 0 < b) :
    a / b * (b / c) = a / c := by
  obtain ⟨m, rfl⟩ := hb
  obtain ⟨l, rfl⟩ := hc
  have hc0 : 0 < c := Nat.pos_of_ne_zero (by rintro rfl; simp at hb0)
  rw [Nat.mul_div_cancel_left _ hb0, Nat.mul_div_cancel_left _ hc0, mul_assoc,
    Nat.mul_div_cancel_left _ hc0, mul_comm]

/-- The constant `(-1) ^ d * P(0)`, the norm of the residue of `X` at `P`. -/
def monicNormUnit (hP : Irreducible P) (hm : P.Monic) (hPX : P ≠ X) : kˣ :=
  (-1) ^ P.natDegree * Units.mk0 (P.coeff 0) (coeff_zero_ne_zero_of_monic_irreducible hP hm hPX)

/-- The product formula for a monic irreducible first entry `P ≠ X`. -/
theorem finprod_ratFuncX_monic (hζ : (primitiveRoots n (RatFunc k)).Nonempty)
    (hP : Irreducible P) (hm : P.Monic) (hPX : P ≠ X) :
    ∏ᶠ v : AlgebraicCurve.Place k (RatFunc k),
      curvePlaceHilbertSymbol hζ v (ratFuncPolyUnit hP.ne_zero) (ratFuncXUnit k) = 1 := by
  have hn := dvd_card_sub_one_of_ratFunc hζ
  have hX0 : (RatFunc.X : RatFunc k) ≠ 0 := RatFunc.X_ne_zero
  have hX : ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X := rfl
  have hP0 : algebraMap k[X] (RatFunc k) P ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hP.ne_zero
  have hc0 := coeff_zero_ne_zero_of_monic_irreducible hP hm hPX
  -- orders of `P` and `X` at the three places
  have hPP : (RationalFunctionField.finitePlace k hP).ord
      ((ratFuncPolyUnit hP.ne_zero : (RatFunc k)ˣ) : RatFunc k) = 1 :=
    ord_finitePlace_self hP
  have hXP : (RationalFunctionField.finitePlace k hP).ord
      ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) = 0 := by
    rw [hX, ← RatFunc.algebraMap_X]
    exact ord_finitePlace_eq_zero hP (not_dvd_X_of_monic_irreducible hP hm hPX)
  have hP0' : (ratFuncZeroPlace k).ord
      ((ratFuncPolyUnit hP.ne_zero : (RatFunc k)ˣ) : RatFunc k) = 0 :=
    ord_finitePlace_eq_zero irreducible_X (not_X_dvd_of_monic_irreducible hP hm hPX)
  have hPI : (ratFuncInfinitePlace k).ord
      ((ratFuncPolyUnit hP.ne_zero : (RatFunc k)ˣ) : RatFunc k) = -(P.natDegree : ℤ) :=
    ord_ratFuncInfinitePlace_polynomial hP.ne_zero
  have hne0 : RationalFunctionField.finitePlace k hP ≠ ratFuncZeroPlace k := by
    intro h
    have h' := hPP
    rw [h, hP0'] at h'
    exact zero_ne_one h'
  have hneI : RationalFunctionField.finitePlace k hP ≠ ratFuncInfinitePlace k :=
    ofHeightOneSpectrum_ne_ratFuncInfinitePlace _
  -- the value at `P`
  have hvP : curvePlaceHilbertSymbol hζ (RationalFunctionField.finitePlace k hP)
      (ratFuncPolyUnit hP.ne_zero) (ratFuncXUnit k) =
      restrictRootsOfUnity (algebraMap k (RatFunc k)) n
        (unitsPowRootsOfUnity hn (monicNormUnit hP hm hPX)) := by
    have hy := curvePlaceTameSymbol_mul_residue_eq_one
      (RationalFunctionField.finitePlace k hP) (ratFuncPolyUnit hP.ne_zero)
      (ratFuncXUnit k) ⟨RatFunc.X, X_mem_ofHeightOneSpectrum _⟩ 1 0 hPP hXP (by
        rw [show (-1 : RatFunc k) ^ ((1 : ℤ) * 0) *
            ((ratFuncPolyUnit hP.ne_zero : (RatFunc k)ˣ) : RatFunc k) ^ (0 : ℤ) *
            ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) ^ (-(1 : ℤ)) *
            (RatFunc.X : RatFunc k) - 1 = 0 by
          rw [hX]
          simp [inv_mul_cancel₀ hX0], map_zero]
        exact zero_lt_one)
    refine curvePlaceHilbertSymbol_eq_restrict hζ _ _ _ _ _ hy ?_
    have := finite_finitePlace_residueField_of_finite hP
    have hq1 : 1 < Nat.card k := Finite.one_lt_card
    have hdvd : Nat.card k - 1 ∣ Nat.card k ^ P.natDegree - 1 :=
      Nat.sub_one_dvd_pow_sub_one _ _
    have ht : ((monicNormUnit hP hm hPX : kˣ) : k) =
        Algebra.norm k (residue (RationalFunctionField.finitePlace k hP).toValuationSubring
          ⟨RatFunc.X, X_mem_ofHeightOneSpectrum _⟩) := by
      rw [norm_residue_X_finitePlace hP hm, monicNormUnit, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_neg, Units.val_one, Units.val_mk0]
    rw [coe_unitsPowRootsOfUnity, Units.val_pow_eq_pow_val, map_pow, ht,
      FiniteField.algebraMap_norm_eq_pow, ← pow_mul, natCard_finitePlace_residueField hP,
      nat_div_mul_div hdvd hn (by omega)]
  -- the value at `(X)`
  have hv0 : curvePlaceHilbertSymbol hζ (ratFuncZeroPlace k) (ratFuncPolyUnit hP.ne_zero)
      (ratFuncXUnit k) = restrictRootsOfUnity (algebraMap k (RatFunc k)) n
        (unitsPowRootsOfUnity hn (Units.mk0 (P.coeff 0) hc0)⁻¹) := by
    refine curvePlaceHilbertSymbol_eq_of_card hζ _ natCard_ratFuncZeroPlace_residueField hn
      _ _ _ (curvePlaceTameSymbol_mul_algebraMap_eq_one _ _ _ _ 0 1 hP0'
        ord_ratFuncZeroPlace_X ?_)
    rw [show (-1 : RatFunc k) ^ ((0 : ℤ) * 1) *
        ((ratFuncPolyUnit hP.ne_zero : (RatFunc k)ˣ) : RatFunc k) ^ (1 : ℤ) *
        ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) ^ (-(0 : ℤ)) *
        algebraMap k (RatFunc k) (((Units.mk0 (P.coeff 0) hc0)⁻¹ : kˣ) : k) - 1 =
        algebraMap k[X] (RatFunc k) (P * C (P.coeff 0)⁻¹ - 1) by
      rw [map_sub, map_mul, map_one, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C,
        Units.val_inv_eq_inv_val, Units.val_mk0]
      simp]
    change (AlgebraicCurve.Place.ofHeightOneSpectrum (K := k) (F := RatFunc k)
      (RationalFunctionField.heightOneSpectrumOfIrreducible k irreducible_X)).adicValuation _ < 1
    rw [adicValuation_ofHeightOneSpectrum, HeightOneSpectrum.valuation_lt_one_iff_mem,
      RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal, Ideal.mem_span_singleton,
      X_dvd_iff]
    simp [hc0]
  -- the value at infinity
  have hvI : curvePlaceHilbertSymbol hζ (ratFuncInfinitePlace k)
      (ratFuncPolyUnit hP.ne_zero) (ratFuncXUnit k) =
      restrictRootsOfUnity (algebraMap k (RatFunc k)) n
        (unitsPowRootsOfUnity hn ((-1) ^ P.natDegree)⁻¹) := by
    refine curvePlaceHilbertSymbol_eq_of_card hζ _ natCard_ratFuncInfinitePlace_residueField
      hn _ _ _ (curvePlaceTameSymbol_mul_algebraMap_eq_one _ _ _ _ (-(P.natDegree : ℤ)) (-1)
        hPI ord_ratFuncInfinitePlace_X ?_)
    have hs : (-1 : RatFunc k) ^ P.natDegree * ((-1 : RatFunc k) ^ P.natDegree)⁻¹ = 1 :=
      mul_inv_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [show (-1 : RatFunc k) ^ ((-(P.natDegree : ℤ)) * -1) *
        ((ratFuncPolyUnit hP.ne_zero : (RatFunc k)ˣ) : RatFunc k) ^ (-1 : ℤ) *
        ((ratFuncXUnit k : (RatFunc k)ˣ) : RatFunc k) ^ (-(-(P.natDegree : ℤ))) *
        algebraMap k (RatFunc k) ((((-1 : kˣ) ^ P.natDegree)⁻¹ : kˣ) : k) - 1 =
        algebraMap k[X] (RatFunc k) (X ^ P.natDegree - P) / algebraMap k[X] (RatFunc k) P by
      rw [neg_mul_neg, mul_one, neg_neg, zpow_natCast, zpow_natCast, zpow_neg_one, hX,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
        map_inv₀, map_pow, map_neg, map_one, map_sub, map_pow, RatFunc.algebraMap_X,
        coe_ratFuncPolyUnit, sub_div, div_self hP0]
      calc (-1 : RatFunc k) ^ P.natDegree * (algebraMap k[X] (RatFunc k) P)⁻¹ *
            RatFunc.X ^ P.natDegree * ((-1 : RatFunc k) ^ P.natDegree)⁻¹ - 1
          = RatFunc.X ^ P.natDegree * (algebraMap k[X] (RatFunc k) P)⁻¹ *
            ((-1 : RatFunc k) ^ P.natDegree * ((-1 : RatFunc k) ^ P.natDegree)⁻¹) - 1 := by
            ring
        _ = _ := by rw [hs, mul_one, div_eq_mul_inv]]
    rw [adicValuation_ratFuncInfinitePlace]
    refine inftyValuation_div_lt_one hP.ne_zero ?_
    have h := degree_sub_lt_left (p := (X : k[X]) ^ P.natDegree) (q := P)
      (by rw [degree_X_pow, degree_eq_natDegree hP.ne_zero]) (pow_ne_zero _ X_ne_zero)
      (by rw [leadingCoeff_X_pow, hm.leadingCoeff])
    rwa [degree_X_pow, ← degree_eq_natDegree hP.ne_zero] at h
  -- the support and the product
  have hs : Function.mulSupport (fun v : AlgebraicCurve.Place k (RatFunc k) =>
      curvePlaceHilbertSymbol hζ v (ratFuncPolyUnit hP.ne_zero) (ratFuncXUnit k)) ⊆
      ↑({RationalFunctionField.finitePlace k hP, ratFuncZeroPlace k, ratFuncInfinitePlace k} :
        Finset (AlgebraicCurve.Place k (RatFunc k))) := by
    intro v hv
    rw [Function.mem_mulSupport] at hv
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    rcases place_ratFunc_cases v with ⟨w, rfl⟩ | rfl
    · by_contra hne
      push Not at hne
      have hwP : w ≠ RationalFunctionField.heightOneSpectrumOfIrreducible k hP :=
        fun h => hne.1 (by subst h; rfl)
      have hwX : w ≠ RationalFunctionField.heightOneSpectrumOfIrreducible k
          (irreducible_X (R := k)) := fun h => hne.2.1 (by subst h; rfl)
      exact hv (curvePlaceHilbertSymbol_eq_one_of_ord hζ
        (AlgebraicCurve.Place.ofHeightOneSpectrum w) (ratFuncPolyUnit hP.ne_zero)
        (ratFuncXUnit k)
        (ord_ofHeightOneSpectrum_eq_zero w (notMem_of_ne_heightOneSpectrumOfIrreducible hP w hwP))
        (ord_ofHeightOneSpectrum_X hwX))
    · right; right; rfl
  have hnot : RationalFunctionField.finitePlace k hP ∉
      ({ratFuncZeroPlace k, ratFuncInfinitePlace k} :
        Finset (AlgebraicCurve.Place k (RatFunc k))) := by
    simp [hne0, hneI]
  have hprod : monicNormUnit hP hm hPX *
      ((Units.mk0 (P.coeff 0) hc0)⁻¹ * ((-1 : kˣ) ^ P.natDegree)⁻¹) = 1 := by
    rw [monicNormUnit, mul_assoc, mul_inv_cancel_left, mul_inv_cancel]
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, Finset.prod_insert hnot,
    Finset.prod_pair ratFuncZeroPlace_ne_ratFuncInfinitePlace, hvP, hv0, hvI, ← map_mul,
    ← map_mul, ← map_mul, ← map_mul, hprod, map_one, map_one]

end Monic

/-- The product of the symbols `(c, X)_v` over the places of `k(X)`, as a homomorphism in
`c`. -/
def ratFuncXProduct (hζ : (primitiveRoots n (RatFunc k)).Nonempty) :
    (RatFunc k)ˣ →* rootsOfUnity n (RatFunc k) :=
  MonoidHom.mk' (fun c => ∏ᶠ v : AlgebraicCurve.Place k (RatFunc k),
      curvePlaceHilbertSymbol hζ v c (ratFuncXUnit k)) fun c c' => by
    simp only [curvePlaceHilbertSymbol_mul_left]
    exact finprod_mul_distrib (functionFieldHilbert_tame hζ c _).2
      (functionFieldHilbert_tame hζ c' _).2

theorem ratFuncXProduct_apply (hζ : (primitiveRoots n (RatFunc k)).Nonempty)
    (c : (RatFunc k)ˣ) :
    ratFuncXProduct hζ c = ∏ᶠ v : AlgebraicCurve.Place k (RatFunc k),
      curvePlaceHilbertSymbol hζ v c (ratFuncXUnit k) :=
  rfl

/-- Hilbert reciprocity on `k(X)` with second entry `X`: for every unit `c` of `k(X)`, the
product over all places of the local symbols `(c, X)_v` is one. -/
theorem finprod_curvePlaceHilbertSymbol_ratFuncX
    (hζ : (primitiveRoots n (RatFunc k)).Nonempty) (c : (RatFunc k)ˣ) :
    ∏ᶠ v : AlgebraicCurve.Place k (RatFunc k),
      curvePlaceHilbertSymbol hζ v c (ratFuncXUnit k) = 1 := by
  rw [← ratFuncXProduct_apply]
  have hconst : ∀ u : kˣ,
      ratFuncXProduct hζ (Units.map (algebraMap k (RatFunc k) : k →* RatFunc k) u) = 1 :=
    finprod_ratFuncX_const hζ
  have hmonic : ∀ {P : k[X]} (hP : Irreducible P), P.Monic →
      ratFuncXProduct hζ (ratFuncPolyUnit hP.ne_zero) = 1 := by
    intro P hP hm
    by_cases hPX : P = X
    · subst hPX
      have h : ratFuncPolyUnit hP.ne_zero = ratFuncXUnit k := Units.ext RatFunc.algebraMap_X
      rw [h]
      exact finprod_ratFuncX_X hζ
    · exact finprod_ratFuncX_monic hζ hP hm hPX
  have hpoly : ∀ (p : k[X]) (hp : p ≠ 0), ratFuncXProduct hζ (ratFuncPolyUnit hp) = 1 := by
    intro p
    induction p using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => exact fun h => absurd rfl h
    | h₂ x hx =>
      intro hx0
      obtain ⟨r, -, rfl⟩ := Polynomial.isUnit_iff.mp hx
      rw [ratFuncPolyUnit_C]
      exact hconst _
    | h₃ a p ha hp ih =>
      intro hpa
      rw [ratFuncPolyUnit_mul hp.ne_zero ha, map_mul, ih ha, mul_one]
      have hlc : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp.ne_zero
      have hPm : (p * C p.leadingCoeff⁻¹).Monic := monic_mul_leadingCoeff_inv hp.ne_zero
      have hPi : Irreducible (p * C p.leadingCoeff⁻¹) :=
        (irreducible_mul_isUnit (isUnit_C.mpr (isUnit_iff_ne_zero.mpr (inv_ne_zero hlc)))).mpr
          hp.irreducible
      have hsplit : ratFuncPolyUnit hp.ne_zero =
          ratFuncPolyUnit hPi.ne_zero * ratFuncPolyUnit (C_ne_zero.mpr hlc) := by
        apply Units.ext
        rw [Units.val_mul, coe_ratFuncPolyUnit, coe_ratFuncPolyUnit, coe_ratFuncPolyUnit,
          ← map_mul, mul_assoc, ← C_mul, inv_mul_cancel₀ hlc, C_1, mul_one]
      rw [hsplit, map_mul, hmonic hPi hPm, ratFuncPolyUnit_C, hconst, mul_one]
  have hc : c = ratFuncPolyUnit (RatFunc.num_ne_zero c.ne_zero) *
      (ratFuncPolyUnit (RatFunc.denom_ne_zero (c : RatFunc k)))⁻¹ := by
    apply Units.ext
    rw [Units.val_mul, Units.val_inv_eq_inv_val, coe_ratFuncPolyUnit, coe_ratFuncPolyUnit,
      ← div_eq_mul_inv, RatFunc.num_div_denom]
  rw [hc, map_mul, map_inv, hpoly, hpoly, inv_one, mul_one]

end Rational

end Langlands.KTheory
