import Langlands.BaseChange.UnramifiedHecke
import Langlands.Representation.Unramified.SphericalHeckeSpectrumExistenceProof
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Polynomial.Expand

/-! # Spherical Hecke evaluation for a product of unramified induction factors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence Langlands.Unramified

universe u v w z

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

/-- Every lower spherical Hecke test has a product-algebra element with the prescribed
Satake evaluation at all characters for which the upper and lower Euler labels agree. -/
def UnramifiedInductionProductHeckeEvaluationStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (F : PadicField.{u} p) (ι : Type w) [Fintype ι]
    (E : ι → PadicField.{v} p) (rG : ℕ) (rH d : ι → ℕ)
    (C : Type z) [CommRing C] [Algebra ℂ C] [Nontrivial C]
    (coordinate : ∀ i, SphericalHeckeAlgebra (E i) (rH i) →ₐ[ℂ] C),
    (∀ i, 0 < d i) → rG + 1 = ∑ i, (rH i + 1) * d i →
    ∀ f : SphericalHeckeAlgebra F rG, ∃ g : C,
      ∀ (s : Eigenvalues (rG + 1)) (t : ∀ i, Eigenvalues (rH i + 1))
        (ω : SphericalHeckeAlgebra F rG →ₐ[ℂ] ℂ) (χ : C →ₐ[ℂ] ℂ),
        s.eulerPolynomial = (∏ i, Polynomial.expand ℂ (d i) (t i).eulerPolynomial) →
        IsSatakeCharacter F rG s ω →
        (∀ i, IsSatakeCharacter (E i) (rH i) (t i) (χ.comp (coordinate i))) →
        χ g = ω f

variable {p : ℕ} [Fact p.Prime] {C : Type z} [CommRing C] [Algebra ℂ C]

private def signedNormalization (F : PadicField.{u} p) {r : ℕ} (j : Fin (r + 2)) : ℂ :=
  (Real.sqrt (F.canonicalTopologicalData.residueCardinality : ℝ) : ℂ) ^
    (j.val * (r + 1 - j.val)) * (-1) ^ j.val

private theorem signedNormalization_ne_zero (F : PadicField.{u} p) {r : ℕ} (j : Fin (r + 2)) :
    signedNormalization F j ≠ 0 := by
  have hq : (0 : ℝ) < F.canonicalTopologicalData.residueCardinality := by
    exact_mod_cast Nat.zero_lt_of_lt F.canonicalTopologicalData.residueCardinality_gt_one
  have hsqrt : (Real.sqrt (F.canonicalTopologicalData.residueCardinality : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  exact mul_ne_zero (pow_ne_zero _ hsqrt) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem standardHeckeScalar_eq (F : PadicField.{u} p) {r : ℕ}
    (s : Eigenvalues (r + 1)) (j : Fin (r + 2)) :
    standardHeckeScalar F s j = signedNormalization F j * s.eulerPolynomial.coeff j.val := by
  simp only [standardHeckeScalar, elementaryCoefficient, signedNormalization, mul_assoc]

variable (F : PadicField.{u} p) {r : ℕ} (a : SphericalHeckeAlgebra F r →ₐ[ℂ] C)

private def heckeCoefficient (j : Fin (r + 2)) : C :=
  algebraMap ℂ C (signedNormalization F j)⁻¹ * a (standardHeckeElement F r j)

private def heckePolynomial : Polynomial C :=
  ∑ j : Fin (r + 2), Polynomial.monomial j.val (heckeCoefficient F a j)

private theorem heckePolynomial_coeff (j : Fin (r + 2)) :
    (heckePolynomial F a).coeff j.val = heckeCoefficient F a j := by
  rw [heckePolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_single j]
  · exact Polynomial.coeff_monomial_same _ _
  · intro k _ hkj
    exact Polynomial.coeff_monomial_of_ne _ (fun h => hkj (Fin.ext h.symm))
  · simp

private theorem heckePolynomial_map (χ : C →ₐ[ℂ] ℂ) {t : Eigenvalues (r + 1)}
    (hχ : IsSatakeCharacter F r t (χ.comp a)) :
    (heckePolynomial F a).map χ.toRingHom = t.eulerPolynomial := by
  ext j
  rw [Polynomial.coeff_map]
  by_cases hj : j < r + 2
  · let k : Fin (r + 2) := ⟨j, hj⟩
    have h := hχ k
    change χ (a (standardHeckeElement F r k)) = standardHeckeScalar F t k at h
    change χ ((heckePolynomial F a).coeff k.val) = t.eulerPolynomial.coeff k.val
    rw [heckePolynomial_coeff, heckeCoefficient, map_mul, AlgHom.commutes,
      Algebra.algebraMap_self_apply, h,
      standardHeckeScalar_eq, ← mul_assoc, inv_mul_cancel₀ (signedNormalization_ne_zero F k),
      one_mul]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := t.eulerPolynomial)
      (by rw [Eigenvalues.eulerPolynomial_natDegree]; omega),
      heckePolynomial, Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
    · exact map_zero χ
    · intro k _
      exact Polynomial.coeff_monomial_of_ne _ (by have := k.isLt; omega)

private theorem heckePolynomial_top_isUnit :
    IsUnit ((heckePolynomial F a).coeff (r + 1)) := by
  change IsUnit ((heckePolynomial F a).coeff (Fin.last (r + 1)).val)
  rw [heckePolynomial_coeff, heckeCoefficient]
  exact ((isUnit_iff_ne_zero.mpr (inv_ne_zero (signedNormalization_ne_zero F _))).map _).mul
    ((standardHeckeElement_last_isUnit F r).map a)

private theorem heckePolynomial_natDegree [Nontrivial C] :
    (heckePolynomial F a).natDegree = r + 1 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ (heckePolynomial_top_isUnit F a).ne_zero
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)

/-- Normalize the generating double cosets to Euler coefficients, multiply the
expanded polynomials, and use the inverse of the top generator to treat every test. -/
theorem unramifiedInductionProductHeckeEvaluation :
    UnramifiedInductionProductHeckeEvaluationStatement.{u, v, w, z} := by
  intro p hp F ι hι E rG rH d C hC hAlg hNontrivial coordinate hd hn f
  classical
  let factor (i : ι) := Polynomial.expand C (d i) (heckePolynomial (E i) (coordinate i))
  let P := ∏ i, factor i
  let image (j : Fin (rG + 2)) :=
    algebraMap ℂ C (signedNormalization F j) * P.coeff j.val
  have hleading : ∀ i, IsUnit (factor i).leadingCoeff := by
    intro i
    change IsUnit (Polynomial.expand _ _ _).leadingCoeff
    rw [Polynomial.leadingCoeff_expand (hd i), Polynomial.leadingCoeff,
      heckePolynomial_natDegree]
    exact heckePolynomial_top_isUnit _ _
  have hprod : IsUnit (∏ i, (factor i).leadingCoeff) :=
    IsUnit.prod_univ_iff.mpr hleading
  have hP : P.natDegree = rG + 1 := by
    change (∏ i, factor i).natDegree = rG + 1
    rw [Polynomial.natDegree_prod' Finset.univ factor hprod.ne_zero, hn]
    simp only [factor, Polynomial.natDegree_expand, heckePolynomial_natDegree]
  have hcoeff : IsUnit (P.coeff (rG + 1)) := by
    rw [← hP, ← Polynomial.leadingCoeff]
    change IsUnit (∏ i, factor i).leadingCoeff
    rwa [Polynomial.leadingCoeff_prod' Finset.univ factor hprod.ne_zero]
  obtain ⟨U, hU⟩ : IsUnit (image (Fin.last (rG + 1))) :=
    ((isUnit_iff_ne_zero.mpr (signedNormalization_ne_zero F _)).map _).mul hcoeff
  let Compatible := { b : (SphericalHeckeAlgebra F rG →ₐ[ℂ] ℂ) × (C →ₐ[ℂ] ℂ) //
    ∃ (s : Eigenvalues (rG + 1)) (t : ∀ i, Eigenvalues (rH i + 1)),
      s.eulerPolynomial = (∏ i, Polynomial.expand ℂ (d i) (t i).eulerPolynomial) ∧
      IsSatakeCharacter F rG s b.1 ∧
      ∀ i, IsSatakeCharacter (E i) (rH i) (t i) (b.2.comp (coordinate i)) }
  let upper := AlgHom.pi fun b : Compatible => b.val.2
  let lower := AlgHom.pi fun b : Compatible => b.val.1
  have hgen (j : Fin (rG + 2)) : upper (image j) = lower (standardHeckeElement F rG j) := by
    funext b
    obtain ⟨s, t, hst, hω, hχ⟩ := b.property
    have hmap : P.map b.val.2.toRingHom = s.eulerPolynomial := by
      rw [hst]
      change (Polynomial.mapRingHom b.val.2.toRingHom) (∏ i, factor i) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun i _ => by
        change (Polynomial.expand C (d i) (heckePolynomial (E i) (coordinate i))).map _ = _
        rw [Polynomial.map_expand, heckePolynomial_map _ _ _ (hχ i)]
    have hcoeff' : b.val.2 (P.coeff j.val) = s.eulerPolynomial.coeff j.val := by
      change b.val.2.toRingHom (P.coeff j.val) = _
      rw [← Polynomial.coeff_map, hmap]
    change b.val.2 (algebraMap ℂ C (signedNormalization F j) * P.coeff j.val) =
      b.val.1 (standardHeckeElement F rG j)
    rw [map_mul, AlgHom.commutes, Algebra.algebraMap_self_apply, hω j, standardHeckeScalar_eq,
      hcoeff']
  have hadj :
      Algebra.adjoin ℂ (Set.range (standardHeckeElement F rG)) ≤ upper.range.comap lower := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact ⟨image j, hgen j⟩
  let top := standardHeckeElement F rG (Fin.last (rG + 1))
  have htop : lower top = upper (U : C) := by rw [hU, hgen]
  obtain ⟨m, hm⟩ := sphericalHeckeGeneration p F rG f
  have hmem : lower (top ^ m * f) ∈ upper.range := hadj hm
  have hpower : lower (top ^ m) = upper (↑(U ^ m)) := by
    rw [map_pow, htop, Units.val_pow_eq_pow_val, map_pow]
  have hinv := upper.range.mul_mem (upper.mem_range_self (↑((U ^ m)⁻¹))) hmem
  rw [map_mul lower, hpower, ← mul_assoc, ← map_mul upper, Units.inv_mul, map_one, one_mul] at hinv
  obtain ⟨g, hg⟩ := hinv
  refine ⟨g, ?_⟩
  intro s t ω χ hst hω hχ
  exact congrFun hg (⟨(ω, χ), ⟨s, t, hst, hω, hχ⟩⟩ : Compatible)

end Langlands.BaseChange
