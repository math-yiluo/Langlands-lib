import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRealStandardRate
import Langlands.Representation.Archimedean.RealLanglandsExponentSums
import Langlands.Representation.Archimedean.SmoothFunctionalOrbit

/-! # Bounded Langlands parameters of tempered real GL blocks -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor

open Langlands.RealReductive Langlands.Archimedean Langlands.NormalizedIntertwining.Archimedean
open Langlands.LocalFactor.Archimedean MeasureTheory
open RealLeviDuality RealInducedStandardBound RealLeviChart RealLeviSlices RealTieClasses
  RealLanglandsDominance GramFormula
open scoped Matrix.Norms.Operator TensorProduct InnerProductSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe w

namespace BlockEmbedding
variable {F : Type} [RCLike F] {n : ℕ} {π : HilbertRepresentation.{0,w} (GeneralLinear n F)}
    {b : Block F n} (T : BlockEmbedding π b) (hu : π.IsUnitary)

/-- Restriction of the Hilbert inner product to the block. -/
def form (h : π.IsUnitary) : InvariantPositiveForm b.gkRep where
  inner v w := ⟪T.toLinearMap v, T.toLinearMap w⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  add_left _ _ _ := by rw [map_add, inner_add_left]
  smul_left _ _ _ := by rw [map_smul, inner_smul_left]
  definite v hv := T.injective ((inner_self_eq_zero.mp hv).trans (map_zero _).symm)
  invariant k _ _ := by rw [T.mapK, T.mapK, h]

theorem form_inner (v w : b.KFinite) :
    (T.form hu).inner v w = ⟪T.toLinearMap v, T.toLinearMap w⟫_ℂ := rfl

theorem form_skew (X : Matrix (Fin n) (Fin n) F) (v w : b.KFinite) :
    (T.form hu).inner (b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] X) v) w +
      (T.form hu).inner v (b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] X) w) = 0 := by
  have h := SmoothFunctionalOrbit.inner_lieDerivative_eq_neg π.action hu
    ⟨T.toLinearMap v, (T.mem v).1⟩ ⟨T.toLinearMap w, (T.mem w).1⟩ X
  simp only [form_inner, T.mapLie]
  exact add_eq_zero_iff_neg_eq.mpr h.symm

include T hu in
theorem eigenvalue_re_zero (X : Matrix (Fin n) (Fin n) F) {v : b.KFinite} (hv : v ≠ 0)
    {z : ℂ} (h : b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] X) v = z • v) : z.re = 0 := by
  have hs := T.form_skew hu X v v
  rw [h] at hs
  simp only [form_inner, map_smul, inner_smul_left, inner_smul_right, ← add_mul] at hs
  have hn : T.toLinearMap v ≠ 0 := (map_ne_zero_iff _ T.injective).mpr hv
  have he := (mul_eq_zero.mp hs).resolve_right (mt inner_self_eq_zero.mp hn)
  have hr := congrArg Complex.re he
  simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hr
  linarith

end BlockEmbedding

private theorem zero_of_class_weights {n c : ℕ} (a : Fin n → Fin c) (t : Fin n → ℝ)
    (he : ∀ i j, a i = a j → t i = t j)
    (hlt : ∀ i j, a i < a j → t j < t i)
    (hs : ∑ i, t i = 0) (hw : 0 ≤ ∑ i, (a i : ℝ) * t i) : ∀ i, t i = 0 := by
  let d (i : Fin n) := (a i : ℝ)
  let f (i j : Fin n) := (d i - d j) * (t i - t j)
  have hneg (i j : Fin n) : f i j ≤ 0 := by
    rcases lt_trichotomy (a i) (a j) with h | h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (Nat.cast_le.mpr h.le))
        (sub_nonneg.mpr (hlt i j h).le)
    · simp [f, he i j h]
    · exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (Nat.cast_le.mpr h.le))
        (sub_nonpos.mpr (hlt j i h).le)
  have hnonneg : 0 ≤ ∑ i, ∑ j, f i j := by
    have ht (i : Fin n) : ∑ j, f i j =
        (n : ℝ) * (d i * t i) - (∑ j, d j) * t i + ∑ j, d j * t j := by
      simp only [f, sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, hs]
      ring
    simp only [ht, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hs, mul_zero, sub_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change 0 ≤ ∑ i, d i * t i at hw
    positivity
  have heq : ∑ i, ∑ j, f i j = 0 :=
    le_antisymm (Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ => hneg i j) hnonneg
  have hf (i j : Fin n) : f i j = 0 := by
    have hi := (Finset.sum_eq_zero_iff_of_nonpos
      (fun i _ => Finset.sum_nonpos fun j _ => hneg i j)).mp heq i (Finset.mem_univ _)
    exact (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hneg i j)).mp hi j (Finset.mem_univ _)
  intro i
  have hall (j : Fin n) : t j = t i := by
    rcases mul_eq_zero.mp (hf j i) with h | h
    · exact he j i (Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp h)))
    · exact sub_eq_zero.mp h
  have ht : ∑ _j : Fin n, t i = 0 := (Finset.sum_congr rfl fun j _ => (hall j).symm).trans hs
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht
  exact (mul_eq_zero.mp ht).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt i.isLt)))

variable {n : ℕ} {π : HilbertRepresentation.{0,w} (GeneralLinear n ℝ)}
    {b : Block ℝ n} {ds : List RealBlock}

/-- The position block exponents of a real standard quotient sum to zero
when the quotient embeds into a unitary Hilbert representation. -/
theorem real_sum_exponents_zero (T : BlockEmbedding π b) (hu : π.IsUnitary)
    (hr : realRank ds = n) {p : StdSpace n ds →ₗ[ℂ] b.KFinite} (hp0 : p ≠ 0)
    (hp : IsRealStandardIntertwiner n b.gkRep b.gkLie ds p) :
    ∑ i : Fin n, realPositionBlockExponent ds i = 0 := by
  obtain ⟨v, hv⟩ : ∃ v, p v ≠ 0 := by
    by_contra! h
    exact hp0 (LinearMap.ext h)
  have he : b.gkLie ((1 : ℂ) ⊗ₜ[ℝ] (1 : Matrix (Fin n) (Fin n) ℝ)) (p v) =
      realStandardCentralExponent n ds • p v := by
    rw [← hp.map_realStandardLie, realStandardLie_identity, map_smul]
  have hz := T.eigenvalue_re_zero hu _ hv he
  rw [realStandardCentralExponent, Complex.re_sum,
    Fin.sum_univ_eq_sum_range (fun l => (realPositionExponent ds l).re)] at hz
  have h := sum_expDev_eq_zero ds
  rw [hr] at h
  simp only [expDev, Finset.sum_sub_distrib, hz, zero_sub, neg_eq_zero] at h
  rwa [Fin.sum_univ_eq_sum_range (realPositionBlockExponent ds)]

private theorem bounded_of_positions (hr : realRank ds = n)
    (h : ∀ i : Fin n, realPositionBlockExponent ds i = 0) : IsBoundedReal ds := by
  subst n
  intro x hx
  have hm : realBlockExponent x ∈ realLanglandsExponentList ds := by
    apply List.mem_flatMap.mpr
    refine ⟨x, hx, ?_⟩
    cases x <;> simp [RealBlock.rank]
  rw [realLanglandsExponentList_eq_ofFn, List.mem_ofFn] at hm
  obtain ⟨i, hi⟩ := hm
  exact hi.symm.trans (h i)

theorem isBoundedReal_of_tempered
    [MeasurableSpace (glReal n).zeroGroup] [BorelSpace (glReal n).zeroGroup]
    (μ : Measure (glReal n).zeroGroup) [μ.IsHaarMeasure]
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (ht : IsTempered (glReal n) π μ)
    (h : IsRealHilbertParameter π ds) : IsBoundedReal ds := by
  obtain ⟨b, hb, he, hr, hord, _, p, hp0, hp⟩ := h
  obtain ⟨T⟩ := nonempty_blockEmbedding (b := b) he
  obtain ⟨c, dss, rfl, _, heq, hlt⟩ := exists_tieClasses ds hord
  have hn := (realRank_flat dss).symm.trans hr
  subst hn
  exact bounded_of_positions (realRank_flat dss)
    (zero_of_class_weights (cls (RealLeviSlices.sz dss)) _
      (const_of_tieClasses heq) (strict_of_tieClasses hlt)
      (real_sum_exponents_zero T hu (realRank_flat dss) hp0 hp)
      (real_tempered_weighted_nonneg heq hlt μ hi hu ht T hb hp0 hp))

theorem exists_bounded_realHilbertParameter
    [MeasurableSpace (glReal n).zeroGroup] [BorelSpace (glReal n).zeroGroup]
    (μ : Measure (glReal n).zeroGroup) [μ.IsHaarMeasure]
    (hi : π.IsIrreducible) (hu : π.IsUnitary) (ht : IsTempered (glReal n) π μ) :
    ∃ ds, IsRealHilbertParameter π ds ∧ IsBoundedReal ds := by
  obtain ⟨ds, hds⟩ := exists_realHilbertParameter π hu hi
  exact ⟨ds, hds, isBoundedReal_of_tempered μ hi hu ht hds⟩

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanGLFactor
