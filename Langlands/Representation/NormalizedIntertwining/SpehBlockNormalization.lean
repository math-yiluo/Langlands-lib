import Langlands.Representation.NormalizedIntertwining.NormalizingFactor
import Langlands.Representation.NormalizedIntertwining.SpehBlockPairFactors
import Langlands.Representation.NormalizedIntertwining.SpehBlockPermutations
import Langlands.Representation.RankinSelberg.SquareIntegrableLPolynomialNonvanishingProof

/-! Normalizing products for permutations of whole segments. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Polynomial RankinSelberg

universe uF uV

variable {m : ℕ} (n k : Fin m → ℕ) (σ : Equiv.Perm (Fin m))

private theorem product_eq_of_segmentPairProducts {M : Type*} [CommMonoid M]
    (x : ∀ i, Fin (k i + 1) → ℂ)
    (t : Fin m → ℂ) (u : Fin (∑ i, (k i + 1)) → ℂ)
    (hu : ∀ i c, u (segmentPosition k ⟨i, c⟩) = x i c.rev + t i)
    (f : Fin m → Fin m → ℂ → M)
    (g : Fin (∑ i, (k i + 1)) → Fin (∑ i, (k i + 1)) → ℂ → M)
    (h : ∀ ij ∈ permutationInversions m σ, ∀ c d z,
      g (segmentPosition k ⟨ij.1, c⟩) (segmentPosition k ⟨ij.2, d⟩) z = f ij.1 ij.2 z)
    (a : ℂ) :
    ∏ ab ∈ permutationInversions _ (segmentBlockPermutation n k σ),
        g ab.1 ab.2 (a + u ab.1 - u ab.2) =
      ∏ ij ∈ permutationInversions m σ, ∏ c : Fin (k ij.1 + 1), ∏ d : Fin (k ij.2 + 1),
        f ij.1 ij.2 (a + t ij.1 - t ij.2 + x ij.1 c - x ij.2 d) := by
  rw [prod_segmentBlockPermutation_inversions n k σ
    (fun ab => g ab.1 ab.2 (a + u ab.1 - u ab.2))]
  refine Finset.prod_congr rfl fun ij hij => ?_
  let w (c : Fin (k ij.1 + 1)) (d : Fin (k ij.2 + 1)) :=
    f ij.1 ij.2 (a + t ij.1 - t ij.2 + x ij.1 c - x ij.2 d)
  change _ = ∏ c, ∏ d, w c d
  calc
    _ = ∏ c : Fin (k ij.1 + 1), ∏ d : Fin (k ij.2 + 1), w c.rev d.rev := by
      refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun d _ => ?_
      rw [h ij hij, hu, hu]
      dsimp only [w]
      congr 1
      ring
    _ = ∏ c : Fin (k ij.1 + 1), ∏ d : Fin (k ij.2 + 1), w c.rev d := by
      exact Finset.prod_congr rfl fun c _ => Equiv.prod_comp Fin.revPerm (w c.rev)
    _ = _ := Equiv.prod_comp Fin.revPerm (fun c => ∏ d, w c d)

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- The coarse and fine Laurent normalizing factors have the same numerator
and denominator after restriction to the reversed constituent parameters. -/
theorem normalizingFactors_eq_of_segmentPairProducts
    (x : ∀ i, Fin (k i + 1) → ℂ)
    (t : Fin m → ℂ) (u : Fin (∑ i, (k i + 1)) → ℂ)
    (hu : ∀ i c, u (segmentPosition k ⟨i, c⟩) = x i c.rev + t i)
    (L P : Fin m → Fin m → ℂ[X]) (e b : Fin m → Fin m → ℂˣ × ℤ)
    (Lf : Fin (∑ i, (k i + 1)) → Fin (∑ i, (k i + 1)) → ℂ[X])
    (ef : Fin (∑ i, (k i + 1)) → Fin (∑ i, (k i + 1)) → ℂˣ × ℤ)
    (hconst : ∀ ij ∈ permutationInversions m σ, ∀ c d,
      Lf (segmentPosition k ⟨ij.1, c⟩) (segmentPosition k ⟨ij.2, d⟩) = P ij.1 ij.2 ∧
      ef (segmentPosition k ⟨ij.1, c⟩) (segmentPosition k ⟨ij.2, d⟩) = b ij.1 ij.2)
    (hL : ∀ ij ∈ permutationInversions m σ, ∀ s,
      (L ij.1 ij.2).eval (spectralPoint T.residueCardinality s) =
        ∏ c : Fin (k ij.1 + 1), ∏ d : Fin (k ij.2 + 1),
          (P ij.1 ij.2).eval (spectralPoint T.residueCardinality
            (s + x ij.1 c - x ij.2 d)))
    (he : ∀ ij ∈ permutationInversions m σ, ∀ s,
      epsilonMonomial T.residueCardinality (e ij.1 ij.2).1 (e ij.1 ij.2).2 s =
        ∏ c : Fin (k ij.1 + 1), ∏ d : Fin (k ij.2 + 1),
          epsilonMonomial T.residueCardinality (b ij.1 ij.2).1 (b ij.1 ij.2).2
            (s + x ij.1 c - x ij.2 d)) :
    normalizingNumerator T (segmentBlockPermutation n k σ) Lf u =
        normalizingNumerator T σ L t ∧
      normalizingDenominator T (segmentBlockPermutation n k σ) Lf ef u =
        normalizingDenominator T σ L e t := by
  let eval (R : ℂ[X]) (s : ℂ) := R.eval (spectralPoint T.residueCardinality s)
  let monomial (c : ℂˣ × ℤ) := epsilonMonomial T.residueCardinality c.1 c.2
  have hpoly (a : ℂ) :
      ∏ ab ∈ permutationInversions _ (segmentBlockPermutation n k σ),
          eval (Lf ab.1 ab.2) (a + u ab.1 - u ab.2) =
        ∏ ij ∈ permutationInversions m σ, eval (L ij.1 ij.2) (a + t ij.1 - t ij.2) := by
    rw [product_eq_of_segmentPairProducts n k σ x t u hu
      (fun i j => eval (P i j)) (fun i j => eval (Lf i j))
      (fun ij hij c d z => congrArg (fun R => eval R z) (hconst ij hij c d).1)]
    exact Finset.prod_congr rfl fun ij hij => (hL ij hij _).symm
  have hmonomial (a : ℂ) :
      ∏ ab ∈ permutationInversions _ (segmentBlockPermutation n k σ),
          monomial (ef ab.1 ab.2) (a + u ab.1 - u ab.2) =
        ∏ ij ∈ permutationInversions m σ, monomial (e ij.1 ij.2) (a + t ij.1 - t ij.2) := by
    rw [product_eq_of_segmentPairProducts n k σ x t u hu
      (fun i j => monomial (b i j)) (fun i j => monomial (ef i j))
      (fun ij hij c d z => congrArg (fun R => monomial R z) (hconst ij hij c d).2)]
    exact Finset.prod_congr rfl fun ij hij => (he ij hij _).symm
  refine ⟨hpoly 1, ?_⟩
  simp only [normalizingDenominator, Finset.prod_mul_distrib]
  have hpoly₀ := hpoly 0
  have hmonomial₀ := hmonomial 0
  simp only [zero_add] at hpoly₀ hmonomial₀
  exact congrArg₂ (· * ·) hpoly₀ hmonomial₀

section CertifiedProducts

open Classification PadicField.TopologicalData

variable (F : PadicField.{uF} p)

local instance spehBlockNormalizationTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology

local instance spehBlockNormalizationGroup (r : ℕ) :
    IsTopologicalGroup (GeneralLinear r F.Carrier) :=
  F.canonicalTopologicalData.generalLinearTopologicalGroup r

variable (π : ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

/-- The centered segment datum in the coordinates of `segmentBlockShape`. -/
def centeredSegmentDatum (i : Fin m) : SpehDatum.{uF, uV} F F.canonicalTopologicalData where
  rank := n i + 1
  rank_pos := (n i).succ_pos
  length := k i + 1
  length_pos := (k i).succ_pos
  delta := π i

theorem centeredSegmentDatum_exponent (i : Fin m) (c : Fin (k i + 1)) :
    (centeredSegmentDatum n k F π i).exponent c = (k i : ℝ) / 2 - (c : ℕ) := by
  simp [centeredSegmentDatum, SpehDatum.exponent]

variable (ψ : UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)

set_option maxHeartbeats 1500000 in
/-- Compare the normalizing factors certified on the coarse Speh blocks and
on the fine blocks after the sorting permutation, its inverse, and segment
reversal. The coarse numerator is nonzero wherever every inverted fine
parameter difference has real part greater than `-1`. -/
theorem normalizingFactors_eq_for_centeredSegments
    (hImage : LanglandsQuotientImageStatement.{uF, uV})
    (J : Blocks.{uF, max uF uV} F.canonicalTopologicalData (segmentBlockShape n k))
    (hJ : ∀ i, (centeredSegmentDatum n k F π i).IsSpeh (J i))
    (w' : Equiv.Perm (Fin (∑ i, (k i + 1))))
    (t : Fin m → ℂ) :
    let S := segmentShape n k
    let π' := permutedBlocks (B := S) w'⁻¹ (segmentBlocks F.canonicalTopologicalData k π)
    let ρ := permutedBlocks (B := permutedShape S w'⁻¹) w' π'
    let ξ := permutedBlocks (segmentReversal k) ρ
    let u := permutedParameter (B := permutedShape (permutedShape S w'⁻¹) w')
      (segmentReversal k) (permutedParameter w' (permutedParameter (B := S) w'⁻¹ (segmentParameter k t)))
    ∀ L e Lf ef,
      IsInversionPairFactors F ψ ν σ J L e →
      IsInversionPairFactors F ψ ν (segmentBlockPermutation n k σ) ξ Lf ef →
      normalizingNumerator F.canonicalTopologicalData (segmentBlockPermutation n k σ) Lf u =
          normalizingNumerator F.canonicalTopologicalData σ L t ∧
        normalizingDenominator F.canonicalTopologicalData (segmentBlockPermutation n k σ) Lf ef u =
          normalizingDenominator F.canonicalTopologicalData σ L e t ∧
        ((∀ ab ∈ permutationInversions _ (segmentBlockPermutation n k σ),
            -1 < (u ab.1 - u ab.2).re) →
          normalizingNumerator F.canonicalTopologicalData σ L t ≠ 0) := by
  intro S π' ρ ξ u L e Lf ef hL hLf
  let d := centeredSegmentDatum n k F π
  have hd (i : Fin m) : (d i).IsDiscreteSeries := (hJ i).1
  have hd' (i : Fin m) : (d i).dual.IsDiscreteSeries := (d i).dual_isDiscreteSeries (hd i)
  have hdual (i : Fin m) := (d i).dual_isIrreducibleQuotient hImage ψ ν (J i) (hJ i)
  have hindex (i : Fin m) (c : Fin (k i + 1)) :
      ((segmentPosition k).symm
        ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, c⟩))))) =
        ⟨i, c.rev⟩ := by
    rw [inv_inv, segmentReversal_inv_segmentPosition]
    change (segmentPosition k).symm (w' (w'.symm _)) = _
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  have hu (i : Fin m) (c : Fin (k i + 1)) :
      u (segmentPosition k ⟨i, c⟩) = ((d i).exponent c.rev : ℂ) + t i := by
    let a := (segmentPosition k).symm
      ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ (segmentPosition k ⟨i, c⟩))))
    change (((k a.1 : ℝ) / 2 - (a.2 : ℕ) : ℝ) : ℂ) + t a.1 = _
    rw [show a = ⟨i, c.rev⟩ from hindex i c, centeredSegmentDatum_exponent]
  have hconstituent (i j : Fin m) (hij : (i, j) ∈ permutationInversions m σ)
      (c : Fin (k i + 1)) (l : Fin (k j + 1)) :
      let a := segmentPosition k ⟨i, c⟩
      let b := segmentPosition k ⟨j, l⟩
      IsPadicRankLPolynomial F ψ ν.val (π i).representation (π j).contragredient.representation
          (Lf a b) ∧
        IsPadicRankEpsilonFactor F ψ ν.val (π i).representation (π j).contragredient.representation
          (ef a b) := by
    intro a b
    let f (z : Fin (∑ i, (k i + 1))) :=
      ((segmentPosition k).symm ((w'⁻¹)⁻¹ (w'⁻¹ ((segmentReversal k)⁻¹ z)))).1
    have hf := hLf (a, b) ((mem_segmentBlockPermutation_inversions_iff n k σ i j c l).mpr hij)
    change IsBlockPairLPolynomial.{uF, uV} F ψ ν (π (f a)) (π (f b)).contragredient (Lf a b) ∧
      IsBlockPairEpsilonFactor.{uF, uV} F ψ ν (π (f a)) (π (f b)).contragredient (ef a b) at hf
    have ha : f a = i := congrArg Sigma.fst (hindex i c)
    have hb : f b = j := congrArg Sigma.fst (hindex j l)
    rw [ha, hb] at hf
    exact ⟨hf.1.toPadicRankLPolynomial F ψ ν (hd i).1 (hd' j).1
        (hd i).2.2.isEssentiallySquareIntegrable (hd' j).2.2.isEssentiallySquareIntegrable,
      hf.2.toPadicRankEpsilonFactor F ψ ν (hd i).1 (hd' j).1
        (hd i).2.2.isEssentiallySquareIntegrable (hd' j).2.2.isEssentiallySquareIntegrable⟩
  let first (i : Fin m) := segmentPosition k ⟨i, (0 : Fin (k i + 1))⟩
  let P (i j : Fin m) := Lf (first i) (first j)
  let b (i j : Fin m) := ef (first i) (first j)
  have hfirst (i j : Fin m) (hij : (i, j) ∈ permutationInversions m σ) :=
    hconstituent i j hij 0 0
  have hfactors := normalizingFactors_eq_of_segmentPairProducts n k σ F.canonicalTopologicalData
    (fun i c => ((d i).exponent c : ℂ)) t u hu L P e b Lf ef
    (fun ij hij c l => ⟨(hconstituent ij.1 ij.2 hij c l).1.unique (hfirst ij.1 ij.2 hij).1,
      (hconstituent ij.1 ij.2 hij c l).2.unique (hfirst ij.1 ij.2 hij).2⟩)
    (fun ij hij s => (hL ij hij).1.eval_eq_prod_of_centeredQuotients F ψ ν (hd ij.1)
      (hd' ij.2) (hJ ij.1).2.1 (hdual ij.2) (hfirst ij.1 ij.2 hij).1 s)
    (fun ij hij s => (hL ij hij).2.monomial_eq_prod_of_centeredQuotients F ψ ν (hd ij.1)
      (hd' ij.2) (hJ ij.1).2.1 (hdual ij.2) (hfirst ij.1 ij.2 hij).2 s)
  refine ⟨hfactors.1, hfactors.2, fun hpos => ?_⟩
  rw [← hfactors.1]
  change (∏ ab ∈ permutationInversions _ (segmentBlockPermutation n k σ),
    (Lf ab.1 ab.2).eval (spectralPoint F.canonicalTopologicalData.residueCardinality
      (1 + u ab.1 - u ab.2))) ≠ 0
  rw [prod_segmentBlockPermutation_inversions n k σ (fun ab =>
    (Lf ab.1 ab.2).eval (spectralPoint F.canonicalTopologicalData.residueCardinality
      (1 + u ab.1 - u ab.2)))]
  refine Finset.prod_ne_zero_iff.mpr fun ij hij => Finset.prod_ne_zero_iff.mpr fun c _ =>
    Finset.prod_ne_zero_iff.mpr fun l _ => ?_
  let a := segmentPosition k ⟨ij.1, c⟩
  let b := segmentPosition k ⟨ij.2, l⟩
  have hP := (hconstituent ij.1 ij.2 hij c l).1
  change IsPadicSymmetricLPolynomial F ψ ν.val
    (π ij.1).representation (π ij.2).contragredient.representation (Lf a b) at hP
  have hab := hpos (a, b) ((mem_segmentBlockPermutation_inversions_iff n k σ ij.1 ij.2 c l).mpr hij)
  apply hP.eval_ne_zero_of_squareIntegrable (hd ij.1).1 (hd ij.1).2.2 (hd' ij.2).1 (hd' ij.2).2.2
  have hq := F.canonicalTopologicalData.residueCardinality_gt_one
  rw [spectralPoint, Complex.norm_natCast_cpow_of_pos (Nat.zero_lt_one.trans hq), Complex.neg_re]
  apply Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hq)
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re] at hab ⊢
  linarith

end CertifiedProducts

end Langlands.NormalizedIntertwining
