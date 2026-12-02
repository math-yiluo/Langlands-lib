import Langlands.AnthropicFLT.Definitions.Def_AlgebraicCurve_RatFuncPlaces
import Langlands.Global.AdelicFunctoriality.UnramifiedUnitNorm
import Mathlib.NumberTheory.RatFunc.Ostrowski
import Mathlib.FieldTheory.Finiteness

/-!
# The places of the rational function field

Every place of `k(X)` over `k` is either the place of a height-one prime of `k[X]` or the
place at infinity, the valuation ring of the degree valuation. This file builds the place
at infinity, identifies the normalized valuations of both kinds of places, shows that
the residue field at infinity is `k`, and shows that over a finite field with `q` elements
the residue field at the place of an irreducible polynomial of degree `d` has `q ^ d`
elements.
-/

noncomputable section

universe u

open Polynomial IsDedekindDomain WithZero IsLocalRing AlgebraicCurve

open scoped Classical

namespace Langlands.Global

section OfHeightOneSpectrum

variable {K F R : Type*} [Field K] [Field F] [Algebra K F] [CommRing R] [IsDedekindDomain R]
  [Algebra R F] [IsFractionRing R F] [Algebra K R] [IsScalarTower K R F]

/-- The normalized valuation of every place has all of `ℤᵐ⁰` as its image. -/
theorem place_adicValuation_surjective (v : Place K F) : Function.Surjective v.adicValuation :=
  HeightOneSpectrum.valuation_surjective (K := F) v.heightOneSpectrum

/-- The normalized valuation of the place of a height-one prime is its adic valuation. -/
theorem adicValuation_ofHeightOneSpectrum (w : HeightOneSpectrum R) :
    (Place.ofHeightOneSpectrum (K := K) (F := F) w).adicValuation = w.valuation F :=
  AdelicFunctoriality.valuation_eq_of_isEquiv_of_surjective
    (Place.isEquiv_adicValuation_ofHeightOneSpectrum w).symm
    (place_adicValuation_surjective _) (HeightOneSpectrum.valuation_surjective (K := F) w)

/-- A generator of the prime has order one at its place. -/
theorem ord_ofHeightOneSpectrum_generator (w : HeightOneSpectrum R) {π : R} (hπ : π ≠ 0)
    (hw : w.asIdeal = Ideal.span {π}) :
    (Place.ofHeightOneSpectrum (K := K) (F := F) w).ord (algebraMap R F π) = 1 := by
  rw [Place.ord, adicValuation_ofHeightOneSpectrum, w.valuation_of_algebraMap,
    w.intValuation_singleton hπ hw, log_exp, neg_neg]

/-- An element outside the prime has order zero at its place. -/
theorem ord_ofHeightOneSpectrum_eq_zero (w : HeightOneSpectrum R) {q : R} (hq : q ∉ w.asIdeal) :
    (Place.ofHeightOneSpectrum (K := K) (F := F) w).ord (algebraMap R F q) = 0 := by
  have hq0 : q ≠ 0 := fun h => hq (h ▸ w.asIdeal.zero_mem)
  by_contra h
  exact hq ((Place.ord_ofHeightOneSpectrum_ne_zero_iff w hq0).mp h)

end OfHeightOneSpectrum

variable (k : Type u) [Field k]

/-- The place at infinity of `k(X)`, the valuation ring of the degree valuation
`f ↦ exp (deg f)`. -/
def ratFuncInfinitePlace : Place k (RatFunc k) where
  toValuationSubring := (RatFunc.inftyValuation k).valuationSubring
  algebraMap_mem' a := by
    rw [Valuation.mem_valuationSubring_iff]
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · exact (Valuation.IsTrivialOn.eq_one a ha).le
  ne_top' := by
    rw [ne_eq, Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance
  isPrincipalIdealRing' := Valuation.valuationSubring_isPrincipalIdealRing _

@[simp]
theorem ratFuncInfinitePlace_toValuationSubring :
    (ratFuncInfinitePlace k).toValuationSubring = (RatFunc.inftyValuation k).valuationSubring :=
  rfl

theorem inftyValuation_surjective : Function.Surjective (RatFunc.inftyValuation k) := by
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, map_zero _⟩
  · exact ⟨RatFunc.X ^ log x, by rw [RatFunc.inftyValuation.X_zpow, exp_log hx]⟩

/-- The normalized valuation at infinity is the degree valuation. -/
theorem adicValuation_ratFuncInfinitePlace :
    (ratFuncInfinitePlace k).adicValuation = RatFunc.inftyValuation k :=
  AdelicFunctoriality.valuation_eq_of_isEquiv_of_surjective
    ((ratFuncInfinitePlace k).isEquiv_adicValuation_of_valuationSubring_eq rfl).symm
    (place_adicValuation_surjective _) (inftyValuation_surjective k)

variable {k}

/-- The order at infinity is minus the degree. -/
theorem ord_ratFuncInfinitePlace {f : RatFunc k} (hf : f ≠ 0) :
    (ratFuncInfinitePlace k).ord f = -f.intDegree := by
  rw [Place.ord, adicValuation_ratFuncInfinitePlace, RatFunc.inftyValuation_apply,
    RatFunc.inftyValuation_of_nonzero k hf, log_exp]

theorem mem_ratFuncInfinitePlace_iff (f : RatFunc k) :
    f ∈ (ratFuncInfinitePlace k).toValuationSubring ↔ RatFunc.inftyValuation k f ≤ 1 :=
  Iff.rfl

theorem X_notMem_ratFuncInfinitePlace :
    (RatFunc.X : RatFunc k) ∉ (ratFuncInfinitePlace k).toValuationSubring := by
  rw [mem_ratFuncInfinitePlace_iff, RatFunc.inftyValuation.X, not_le, ← exp_zero, exp_lt_exp]
  exact zero_lt_one

theorem X_mem_ofHeightOneSpectrum (w : HeightOneSpectrum k[X]) :
    (RatFunc.X : RatFunc k) ∈
      (Place.ofHeightOneSpectrum (K := k) (F := RatFunc k) w).toValuationSubring := by
  rw [← RatFunc.algebraMap_X]
  exact RationalFunctionField.algebraMap_mem_ofHeightOneSpectrum k w X

theorem ofHeightOneSpectrum_ne_ratFuncInfinitePlace (w : HeightOneSpectrum k[X]) :
    Place.ofHeightOneSpectrum (K := k) (F := RatFunc k) w ≠ ratFuncInfinitePlace k := by
  intro h
  have hX := X_mem_ofHeightOneSpectrum w
  rw [h] at hX
  exact X_notMem_ratFuncInfinitePlace hX

/-- Ostrowski's theorem for `k(X)` in terms of places: a place at which `X` is integral is
the place of a height-one prime of `k[X]`. -/
theorem exists_eq_ofHeightOneSpectrum (v : Place k (RatFunc k))
    (hv : (RatFunc.X : RatFunc k) ∈ v.toValuationSubring) :
    ∃ w : HeightOneSpectrum k[X], v = Place.ofHeightOneSpectrum w := by
  have hle : v.adicValuation RatFunc.X ≤ 1 := v.mem_iff_adicValuation_le_one.mp hv
  obtain ⟨w, hw⟩ := RatFunc.valuation_isEquiv_adic_of_valuation_X_le_one hle
  refine ⟨w, Place.ext ?_⟩
  rw [← v.adicValuation_valuationSubring, (Valuation.isEquiv_iff_valuationSubring _ _).mp hw]
  rfl

/-- Ostrowski's theorem for `k(X)` in terms of places: a place at which `X` is not integral
is the place at infinity. -/
theorem eq_ratFuncInfinitePlace (v : Place k (RatFunc k))
    (hv : (RatFunc.X : RatFunc k) ∉ v.toValuationSubring) : v = ratFuncInfinitePlace k := by
  have hlt : 1 < v.adicValuation RatFunc.X :=
    lt_of_not_ge fun h => hv (v.mem_iff_adicValuation_le_one.mpr h)
  have h := RatFunc.valuation_isEquiv_inftyValuation_of_one_lt_valuation_X hlt
  refine Place.ext ?_
  rw [← v.adicValuation_valuationSubring, (Valuation.isEquiv_iff_valuationSubring _ _).mp h]
  rfl

/-- Every place of `k(X)` is the place of a height-one prime of `k[X]` or the place at
infinity. -/
theorem place_ratFunc_cases (v : Place k (RatFunc k)) :
    (∃ w : HeightOneSpectrum k[X], v = Place.ofHeightOneSpectrum w) ∨
      v = ratFuncInfinitePlace k := by
  by_cases hv : (RatFunc.X : RatFunc k) ∈ v.toValuationSubring
  · exact Or.inl (exists_eq_ofHeightOneSpectrum v hv)
  · exact Or.inr (eq_ratFuncInfinitePlace v hv)

/-- An element of degree at most zero differs from a constant by an element of negative
degree. -/
theorem exists_inftyValuation_sub_C_lt_one {x : RatFunc k}
    (hx : RatFunc.inftyValuation k x ≤ 1) :
    ∃ c : k, RatFunc.inftyValuation k (x - RatFunc.C c) < 1 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · exact ⟨0, by simp⟩
  set p := x.num
  set q := x.denom
  have hq : q.Monic := RatFunc.monic_denom x
  have hq0 : algebraMap k[X] (RatFunc k) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr x.denom_ne_zero
  have hdeg : x.intDegree ≤ 0 := by
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero k hx0, ← exp_zero,
      exp_le_exp] at hx
    exact hx
  have hpq : p.natDegree ≤ q.natDegree := by
    have : x.intDegree = (p.natDegree : ℤ) - q.natDegree := rfl
    omega
  obtain ⟨c, hdiv⟩ : ∃ c : k, p /ₘ q = Polynomial.C c :=
    ⟨_, Polynomial.eq_C_of_natDegree_eq_zero (by rw [natDegree_divByMonic p hq]; omega)⟩
  refine ⟨c, ?_⟩
  have hmod : p - q * Polynomial.C c = p %ₘ q := by
    rw [← hdiv]
    exact (eq_sub_of_add_eq (modByMonic_add_div p q)).symm
  have hx' : x * algebraMap k[X] (RatFunc k) q = algebraMap k[X] (RatFunc k) p :=
    (eq_div_iff hq0).mp x.num_div_denom.symm
  have hxe : x - RatFunc.C c =
      algebraMap k[X] (RatFunc k) (p %ₘ q) / algebraMap k[X] (RatFunc k) q := by
    rw [eq_div_iff hq0, ← hmod, sub_mul, hx', map_sub, map_mul, RatFunc.algebraMap_C]
    ring
  rw [hxe]
  rcases eq_or_ne (p %ₘ q) 0 with h0 | h0
  · rw [h0, map_zero, zero_div, map_zero]
    exact zero_lt_one
  · have hr : algebraMap k[X] (RatFunc k) (p %ₘ q) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr h0
    rw [RatFunc.inftyValuation_apply, RatFunc.inftyValuation_of_nonzero k (div_ne_zero hr hq0),
      RatFunc.intDegree_div hr hq0, RatFunc.intDegree_polynomial, RatFunc.intDegree_polynomial,
      ← exp_zero, exp_lt_exp]
    have hlt := degree_modByMonic_lt p hq
    have hlt' : (p %ₘ q).natDegree < q.natDegree :=
      natDegree_lt_natDegree h0 hlt
    omega

/-- The residue field at infinity is `k`. -/
theorem algebraMap_ratFuncInfinitePlace_residueField_bijective :
    Function.Bijective (algebraMap k (ratFuncInfinitePlace k).ResidueField) := by
  refine ⟨(algebraMap k _).injective, fun y => ?_⟩
  obtain ⟨⟨x, hx⟩, rfl⟩ := residue_surjective y
  obtain ⟨c, hc⟩ := exists_inftyValuation_sub_C_lt_one hx
  refine ⟨c, ?_⟩
  rw [eq_comm, ← sub_eq_zero]
  change residue _ ⟨x, hx⟩ - residue _ (algebraMap k (ratFuncInfinitePlace k).toValuationSubring c)
    = 0
  rw [← map_sub, residue_eq_zero_iff, Place.mem_maximalIdeal_iff_adicValuation_lt_one,
    adicValuation_ratFuncInfinitePlace]
  change RatFunc.inftyValuation k (x - algebraMap k (RatFunc k) c) < 1
  rwa [← RatFunc.algebraMap_C, ← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply] at hc

theorem natCard_ratFuncInfinitePlace_residueField :
    Nat.card (ratFuncInfinitePlace k).ResidueField = Nat.card k :=
  (Nat.card_eq_of_bijective _ algebraMap_ratFuncInfinitePlace_residueField_bijective).symm

/-- The residue field at the place of an irreducible polynomial is a finite `k`-module. -/
theorem finite_finitePlace_residueField {P : k[X]} (hP : Irreducible P) :
    Module.Finite k (RationalFunctionField.finitePlace k hP).ResidueField :=
  have : Module.Finite k
      (k[X] ⧸ (RationalFunctionField.heightOneSpectrumOfIrreducible k hP).asIdeal) :=
    (AdjoinRoot.powerBasis hP.ne_zero).finite
  Module.Finite.equiv
    (RationalFunctionField.residueFieldEquivOfHeightOneSpectrum k
      (RationalFunctionField.heightOneSpectrumOfIrreducible k hP)).toLinearEquiv

/-- Over a finite field with `q` elements, the residue field at an irreducible of degree `d`
has `q ^ d` elements. -/
theorem natCard_finitePlace_residueField [Finite k] {P : k[X]} (hP : Irreducible P) :
    Nat.card (RationalFunctionField.finitePlace k hP).ResidueField = Nat.card k ^ P.natDegree := by
  have := finite_finitePlace_residueField hP
  rw [Module.natCard_eq_pow_finrank (K := k), ← Place.deg, RationalFunctionField.deg_finitePlace]

end Langlands.Global
