import Langlands.AbelianScheme.FiniteFieldQuasiLift
import Langlands.GroupScheme.AffineFrobeniusPeriodProof
import Langlands.GroupScheme.FppfHomDescent
import Langlands.AbelianScheme.FiniteFieldFrobeniusBaseChange
import Langlands.AbelianVariety.FiniteField.FrobeniusTateWeilPolynomial
import Langlands.Cohomology.Weights.WeilNumberArithmetic
import Langlands.AbelianScheme.HomFiniteFreeFieldProof

/-! # Lifting the abelian quotient using a Frobenius polynomial -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Polynomial

namespace Langlands.AbelianScheme

namespace FiniteFieldQuasiLift

open Cohomology.Weights

variable {k : Type u} [Field k] [Finite k]
  (A : AbelianScheme (Spec (.of k)))

private theorem coprime {m : ℕ} (hm : 0 < m) :
    IsCoprime (frobeniusMinimalPolynomial A) (X ^ m - (↑(Nat.card k ^ m) : ℚ[X])) := by
  apply (Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ
    (frobeniusMinimalPolynomial A) (X ^ m - (↑(Nat.card k ^ m) : ℚ[X]))).mpr
  intro z
  refine or_iff_not_imp_left.mpr fun hz h => ?_
  have hz' := (isWeilNumber_of_aeval_frobeniusMinimalPolynomial A z (not_ne_iff.mp hz)).pow m
  have hw := hz'.2 (z ^ m) (minpoly.aeval ℚ _)
  rw [map_sub, map_pow, aeval_X, map_natCast, sub_eq_zero] at h
  rw [h] at hw
  have htwo : HasComplexWeight (Nat.card k ^ m) 2 (↑(Nat.card k ^ m) : ℂ) := by
    simp [HasComplexWeight, radius]
  have hq : 1 < Nat.card k := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have he := HasComplexWeight.unique (one_lt_pow₀ hq hm.ne') hw htwo
  exact absurd he (by decide)

private theorem rational_inverse {m : ℕ} (hm : 0 < m) :
    ∃ x : End0 A, endToEnd0 A (fieldFrobenius A ^ m - (↑(Nat.card k ^ m) : End A)) * x = 1 := by
  let π := endToEnd0 A (fieldFrobenius A)
  have hπ : aeval π (frobeniusMinimalPolynomial A) = 0 := by
    rw [show π = frobeniusAlgebraInclusion A (frobeniusAlgebraGenerator A) from rfl,
      aeval_algHom_apply, frobeniusMinimalPolynomial]
    exact (congrArg (frobeniusAlgebraInclusion A)
      (minpoly.aeval ℚ (frobeniusAlgebraGenerator A))).trans (map_zero _)
  obtain ⟨U, V, h⟩ := coprime A hm
  refine ⟨aeval π V, ?_⟩
  rw [mul_comm V] at h
  have hv := congrArg (aeval π) h
  rw [map_add, map_mul, hπ, mul_zero, zero_add, map_mul, map_sub, map_pow, aeval_X,
    map_natCast, map_one] at hv
  rw [map_sub, map_pow, map_natCast]
  exact hv

omit [Finite k] in
private theorem clear_denominator (D : End A) (x : End0 A) (hx : endToEnd0 A D * x = 1) :
    ∃ (N : ℕ) (b : End A), 0 < N ∧ D * b = N • (1 : End A) := by
  obtain ⟨a, ha, f, hf⟩ := Rationalization.exists_integral_multiple x.asHom
  have he : endToEnd0 A (CategoryTheory.End.of f) = a • x :=
    congrArg CategoryTheory.End.of hf
  have hi : Function.Injective (endToEnd0 A) := by
    let := (homFiniteFreeField k A A).1
    intro y z h
    obtain ⟨n, hn, hyz⟩ := (Rationalization.ofHom_eq_iff_exists_zsmul_eq y.asHom z.asHom).mp
      (congrArg CategoryTheory.End.asHom h)
    exact CategoryTheory.End.ext (smul_right_injective _ hn hyz)
  have hmul : D * CategoryTheory.End.of f = a • (1 : End A) := by
    apply hi
    rw [map_mul, he, mul_smul_comm, hx, map_zsmul, map_one]
  refine ⟨a.natAbs, a.sign • CategoryTheory.End.of f, Int.natAbs_pos.mpr ha, ?_⟩
  rw [mul_smul_comm, hmul, smul_smul, Int.sign_mul_self, Nat.cast_smul_eq_nsmul]

/-- On the abelian quotient the Frobenius difference admits a right inverse
up to a positive multiplication map. -/
theorem abelian_inverse {m : ℕ} (hm : 0 < m) :
    ∃ (N : ℕ) (b : A.toCommGroupScheme ⟶ A.toCommGroupScheme), 0 < N ∧
      b ≫ (CommGroupScheme.cardinalFrobenius A.toCommGroupScheme m -
        (Nat.card k ^ m) • 𝟙 A.toCommGroupScheme) = N • 𝟙 A.toCommGroupScheme := by
  obtain ⟨x, hx⟩ := rational_inverse A hm
  obtain ⟨N, b, hN, hb⟩ := clear_denominator A _ x hx
  have hf : commHom (fieldFrobenius A ^ m).asHom =
      CommGroupScheme.cardinalFrobenius A.toCommGroupScheme m :=
    CommGroupScheme.eq_cardinalFrobenius (hom_fieldFrobenius_pow A m)
  refine ⟨N, commHom b.asHom, hN, ?_⟩
  rw [← hf]
  rw [← nsmul_one] at hb
  have h := congrArg CategoryTheory.End.asHom hb
  exact h

open CommGroupScheme Preadditive

private def difference (G : CommGroupScheme (Spec (.of k))) (e m : ℕ) : G ⟶ G :=
  (Nat.card k ^ e) • (cardinalFrobenius G m - (Nat.card k ^ m) • 𝟙 G)

private theorem naturality {G H : CommGroupScheme (Spec (.of k))}
    (f : G ⟶ H) (e m : ℕ) : difference G e m ≫ f = f ≫ difference H e m := by
  simp only [difference, nsmul_comp, comp_nsmul, Preadditive.sub_comp, comp_sub,
    cardinalFrobenius_naturality, Category.id_comp, Category.comp_id]

private theorem affine_zero (G : CommGroupScheme (Spec (.of k)))
    (ha : IsAffineHom G.X.hom) (ht : LocallyOfFiniteType G.X.hom) :
    ∃ e m : ℕ, 0 < m ∧ difference G e m = 0 := by
  obtain ⟨e, m, hm, h⟩ := (GroupScheme.affineFrobeniusPeriod k).2.2 G ha ht
  refine ⟨e, m, hm, ?_⟩
  rw [difference, smul_sub, h _ (cardinalFrobenius_spec G m), smul_smul,
    pow_add, mul_comm (Nat.card k ^ m), sub_self]

omit [Finite k] in
private theorem descend {P B : CommGroupScheme (Spec (.of k))} (q : P ⟶ B)
    [Flat (CommGroupScheme.hom q)] [LocallyOfFinitePresentation (CommGroupScheme.hom q)]
    [Surjective (CommGroupScheme.hom q)] (f : P ⟶ P) (hf : CommGroupScheme.kernelι q ≫ f = 0) :
    ∃ d : B ⟶ P, q ≫ d = f := by
  have hk : GroupScheme.kernelι q.toMul ≫ f.toMul = 0 := by
    change (CommGroupScheme.kernelι q ≫ f).toMul = _
    rw [hf]
    rfl
  obtain ⟨d, hd, -⟩ := GroupScheme.FppfHomDescent.existsUnique_hom q.toMul f.toMul hk
  exact ⟨Additive.ofMul d, congrArg Additive.ofMul hd⟩

omit [Finite k] in
private theorem cancel {P B : CommGroupScheme (Spec (.of k))} (q : P ⟶ B)
    [Flat (CommGroupScheme.hom q)] [LocallyOfFinitePresentation (CommGroupScheme.hom q)]
    [Surjective (CommGroupScheme.hom q)] {f g : B ⟶ B} (h : q ≫ f = q ≫ g) : f = g := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply (cancel_epi (CommGroupScheme.hom q)).mp
  exact congrArg CommGroupScheme.hom h

end FiniteFieldQuasiLift

open FiniteFieldQuasiLift in
/-- An fppf abelian quotient with affine kernel admits a quasi-lift over a finite field. -/
theorem finiteFieldQuasiLift : FiniteFieldQuasiLiftStatement.{u} := by
  intro k _ _ P A q _ hfp _ ha
  have hft : LocallyOfFiniteType (CommGroupScheme.kernel q).X.hom :=
    MorphismProperty.of_isPullback (P := @LocallyOfFiniteType)
      (GroupScheme.kernel_isPullback_scheme q.toMul) inferInstance
  obtain ⟨e, m, hm, h⟩ := affine_zero _ ha hft
  have hk : CommGroupScheme.kernelι q ≫ difference P e m = 0 := by
    rw [← naturality, h, Limits.zero_comp]
  obtain ⟨d, hd⟩ := descend q _ hk
  have hdq : d ≫ q = difference A.toCommGroupScheme e m := by
    apply cancel q
    rw [← Category.assoc, hd, naturality]
  obtain ⟨N, b, hN, hb⟩ := abelian_inverse A hm
  refine ⟨Nat.card k ^ e * N, b ≫ d, Nat.mul_pos (pow_pos Nat.card_pos e) hN,
    ?_, e, m, CommGroupScheme.cardinalFrobenius P m, d, b, hm, rfl, hd, rfl⟩
  rw [Category.assoc, hdq, difference, Preadditive.comp_nsmul, hb, smul_smul]

end Langlands.AbelianScheme
