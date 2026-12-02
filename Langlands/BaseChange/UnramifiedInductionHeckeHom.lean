import Langlands.BaseChange.SatakeCharacter
import Langlands.BaseChange.UnramifiedInductionHeckeHomStatement
import Langlands.Representation.Unramified.SphericalHeckeSpectrumExistenceProof
import Langlands.Representation.Unramified.TopHeckeOperator
import Mathlib.Algebra.Algebra.Pi

/-! # The unramified induction homomorphism of spherical Hecke algebras -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence Langlands.Unramified

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private theorem exists_inducedSpectrum {d rG rH : ℕ} (hd : 0 < d)
    (hn : rG + 1 = (rH + 1) * d) (t : Eigenvalues (rH + 1)) :
    ∃ s : Eigenvalues (rG + 1),
      s.eulerPolynomial = Polynomial.expand ℂ d t.eulerPolynomial := by
  let P := Polynomial.expand ℂ d t.eulerPolynomial
  have hP : P.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_expand hd]
    simp [Polynomial.coeff_zero_eq_eval_zero]
  have hrank : P.natDegree = rG + 1 := by
    simpa [P, Polynomial.natDegree_expand] using hn.symm
  obtain ⟨s, hs⟩ := Eigenvalues.exists_eulerPolynomial P hP
  exact ⟨Sym.cast hrank s, hs⟩

private def dividedIndex {d rG rH : ℕ} (hd : 0 < d)
    (hn : rG + 1 = (rH + 1) * d) (i : Fin (rG + 2)) : Fin (rH + 2) :=
  ⟨i.val / d, by
    have hi : i.val ≤ (rH + 1) * d := (Nat.lt_succ_iff.mp i.isLt).trans_eq hn
    have hdiv := Nat.div_le_div_right (c := d) hi
    rw [Nat.mul_div_cancel _ hd] at hdiv
    exact Nat.lt_succ_of_le hdiv⟩

private theorem dividedIndex_last {d rG rH : ℕ} (hd : 0 < d)
    (hn : rG + 1 = (rH + 1) * d) :
    dividedIndex hd hn (Fin.last (rG + 1)) = Fin.last (rH + 1) := by
  apply Fin.ext
  change (rG + 1) / d = rH + 1
  rw [hn, Nat.mul_div_cancel _ hd]

variable {p : ℕ} [Fact p.Prime]

private def signedNormalization (F : PadicField.{u} p) {r : ℕ} (i : Fin (r + 2)) : ℂ :=
  (Real.sqrt (F.canonicalTopologicalData.residueCardinality : ℝ) : ℂ) ^
    (i.val * (r + 1 - i.val)) * (-1) ^ i.val

private theorem signedNormalization_ne_zero (F : PadicField.{u} p) {r : ℕ} (i : Fin (r + 2)) :
    signedNormalization F i ≠ 0 := by
  have hq : (0 : ℝ) < F.canonicalTopologicalData.residueCardinality := by
    exact_mod_cast Nat.zero_lt_of_lt F.canonicalTopologicalData.residueCardinality_gt_one
  have hsqrt : (Real.sqrt (F.canonicalTopologicalData.residueCardinality : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 hq).ne'
  exact mul_ne_zero (pow_ne_zero _ hsqrt) (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))

private theorem standardHeckeScalar_eq (F : PadicField.{u} p) {r : ℕ}
    (s : Eigenvalues (r + 1)) (i : Fin (r + 2)) :
    standardHeckeScalar F s i = signedNormalization F i * s.eulerPolynomial.coeff i.val := by
  simp only [standardHeckeScalar, elementaryCoefficient, signedNormalization, mul_assoc]

private def generatorImage (F : PadicField.{u} p) (E : PadicField.{v} p)
    {d rG rH : ℕ} (hd : 0 < d) (hn : rG + 1 = (rH + 1) * d)
    (i : Fin (rG + 2)) : SphericalHeckeAlgebra E rH :=
  if d ∣ i.val then
    let j := dividedIndex hd hn i
    algebraMap ℂ (SphericalHeckeAlgebra E rH)
        (signedNormalization F i / signedNormalization E j) * standardHeckeElement E rH j
  else 0

private theorem generatorImage_eval (F : PadicField.{u} p) (E : PadicField.{v} p)
    {d rG rH : ℕ} (hd : 0 < d) (hn : rG + 1 = (rH + 1) * d)
    {s : Eigenvalues (rG + 1)} {t : Eigenvalues (rH + 1)}
    (hst : s.eulerPolynomial = Polynomial.expand ℂ d t.eulerPolynomial)
    {ωF : SphericalHeckeAlgebra F rG →ₐ[ℂ] ℂ}
    {ωE : SphericalHeckeAlgebra E rH →ₐ[ℂ] ℂ}
    (hωF : IsSatakeCharacter F rG s ωF) (hωE : IsSatakeCharacter E rH t ωE)
    (i : Fin (rG + 2)) :
    ωE (generatorImage F E hd hn i) = ωF (standardHeckeElement F rG i) := by
  rw [hωF i, standardHeckeScalar_eq, hst, Polynomial.coeff_expand hd]
  by_cases hi : d ∣ i.val
  · rw [generatorImage, ite_eq_left hi, ite_eq_left hi, map_mul, AlgHom.commutes,
      hωE, standardHeckeScalar_eq]
    change (signedNormalization F i / signedNormalization E (dividedIndex hd hn i)) *
        (signedNormalization E (dividedIndex hd hn i) * t.eulerPolynomial.coeff (i.val / d)) =
      signedNormalization F i * t.eulerPolynomial.coeff (i.val / d)
    rw [← mul_assoc, div_mul_cancel₀ _ (signedNormalization_ne_zero E _)]
  · rw [generatorImage, ite_eq_right hi, ite_eq_right hi, map_zero, mul_zero]

private theorem generatorImage_top_isUnit (F : PadicField.{u} p) (E : PadicField.{v} p)
    {d rG rH : ℕ} (hd : 0 < d) (hn : rG + 1 = (rH + 1) * d) :
    IsUnit (generatorImage F E hd hn (Fin.last (rG + 1))) := by
  have hdiv : d ∣ (Fin.last (rG + 1)).val := by
    rw [Fin.val_last, hn]
    exact dvd_mul_left _ _
  rw [generatorImage, ite_eq_left hdiv]
  dsimp only
  rw [dividedIndex_last]
  exact ((isUnit_iff_ne_zero.mpr (div_ne_zero (signedNormalization_ne_zero F _)
    (signedNormalization_ne_zero E _))).map _).mul (standardHeckeElement_last_isUnit E rH)

/-- Expand the Euler polynomial in the Satake character space. The standard Hecke elements
and the inverse of the top one have preimages in the target spherical Hecke algebra. -/
theorem unramifiedInductionHeckeHom : UnramifiedInductionHeckeHomStatement.{u, v} := by
  intro p hp F E d rG rH hn
  have hd : 0 < d := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.mul_zero] at hn
    exact Nat.succ_ne_zero _ hn
  choose s hs using exists_inducedSpectrum hd hn
  obtain ⟨hexF, _⟩ := satakeCharacter.{u} p F rG
  obtain ⟨hexE, hsepE⟩ := satakeCharacter.{v} p E rH
  choose ωF hF using hexF
  choose ωE hE using hexE
  let SE := AlgHom.pi ωE
  let pullback := AlgHom.pi fun t => ωF (s t)
  have hSE : Function.Injective SE := by
    intro f g h
    apply sub_eq_zero.mp
    apply hsepE
    intro t ψ hψ
    rw [← (hE t).unique hψ, map_sub]
    exact sub_eq_zero.mpr (congrFun h t)
  have hgen (i : Fin (rG + 2)) :
      SE (generatorImage F E hd hn i) = pullback (standardHeckeElement F rG i) := by
    funext t
    exact generatorImage_eval F E hd hn (hs t) (hF (s t)) (hE t) i
  have hadj :
      Algebra.adjoin ℂ (Set.range (standardHeckeElement F rG)) ≤ SE.range.comap pullback := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact ⟨generatorImage F E hd hn i, hgen i⟩
  have hmem (φ : SphericalHeckeAlgebra F rG) : pullback φ ∈ SE.range := by
    let top := standardHeckeElement F rG (Fin.last (rG + 1))
    obtain ⟨U, hU⟩ := generatorImage_top_isUnit F E hd hn
    have htop : pullback top = SE (U : SphericalHeckeAlgebra E rH) := by
      rw [hU, hgen]
    obtain ⟨m, hm⟩ := sphericalHeckeGeneration p F rG φ
    have hφ : pullback (top ^ m * φ) ∈ SE.range := hadj hm
    have hpower : pullback (top ^ m) = SE (↑(U ^ m)) := by
      rw [map_pow, htop, Units.val_pow_eq_pow_val, map_pow]
    have hinv := SE.range.mul_mem (SE.mem_range_self (↑((U ^ m)⁻¹))) hφ
    rwa [map_mul pullback, hpower, ← mul_assoc, ← map_mul SE,
      Units.inv_mul, map_one, one_mul] at hinv
  let eE := AlgEquiv.ofInjective SE hSE
  let b := eE.symm.toAlgHom.comp (pullback.codRestrict SE.range hmem)
  have hb (φ) : SE (b φ) = pullback φ :=
    congrArg Subtype.val (eE.apply_symm_apply (pullback.codRestrict SE.range hmem φ))
  refine ⟨b, ?_, ?_⟩
  · intro s' t ωF' ωE' hst hωF' hωE'
    have hst' : s t = s' := Eigenvalues.eulerPolynomial_injective ((hs t).trans hst.symm)
    rw [← (hF s').unique hωF', ← (hE t).unique hωE', ← hst']
    apply AlgHom.ext
    intro φ
    exact congrFun (hb φ) t
  · intro b' hb'
    apply AlgHom.ext
    intro φ
    apply hSE
    funext t
    exact (DFunLike.congr_fun (hb' (s t) t (ωF (s t)) (ωE t)
      (hs t) (hF (s t)) (hE t)) φ).trans (congrFun (hb φ) t).symm

end Langlands.BaseChange
