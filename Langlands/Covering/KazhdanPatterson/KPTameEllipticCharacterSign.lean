import Langlands.Covering.KazhdanPatterson.KPTameEllipticReduction
import Langlands.Covering.KazhdanPatterson.KPEllipticNormCharacter
import Langlands.Covering.KazhdanPatterson.KPKummerGeneratorNorm
import Langlands.Covering.KazhdanPatterson.KPJordanParity
import Langlands.Covering.KazhdanPatterson.KPEllipticStarSign
import Langlands.JacquetLanglands.RegularCentralizerPolynomial

/-! # The regular elliptic star sign as a character of the root-sum discriminant -/

noncomputable section
namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant)
open GeneralLinearGroup (integralSubgroup)
open ValuativeRel KTheory BaseChange _root_.Polynomial
open LocalField LocalClassField ClassFieldTheory.Local CharZeroLocalField
open JacquetLanglands KummerNorm Module
open scoped Classical

open private kpStarFactorNorms_of_regular_pow from
  Langlands.Covering.KazhdanPatterson.KPStarSignScalarLawProof
open private kp_norm_index from Langlands.Covering.KazhdanPatterson.KPTameHilbertWeight
open private EllipticStar.sign_eval from Langlands.Covering.KazhdanPatterson.KPEllipticStarSign

namespace EllipticStar
variable {F : Type} [Field F] {n r : ℕ} [NeZero n]

private theorem lift_root (E K : Type) [Field E] [Field K] [Algebra F E] [Algebra F K]
    (hζ : (primitiveRoots n F).Nonempty) (x : Fˣ) [IsSplittingField F E (X ^ n - C (x : F))]
    (b : K) (hb : b ^ n = algebraMap F K (x : F)) :
    ∃ (i : E →ₐ[F] K) (t : Eˣ), i t = b ∧ (t : E) ^ n = algebraMap F E (x : F) := by
  let P := X ^ n - C (x : F)
  have hsp : (P.map (algebraMap F K)).Splits := by
    simp only [P, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
    exact X_pow_sub_C_splits_of_isPrimitiveRoot
      ((isPrimitiveRoot_of_mem_primitiveRoots hζ.choose_spec).map_of_injective
        (algebraMap F K).injective) hb
  let i : E →ₐ[F] K := IsSplittingField.lift E P hsp
  have hr : ((P.map (algebraMap F E)).map i.toRingHom).IsRoot b := by
    simp [P, IsRoot, hb]
  obtain ⟨t,ht⟩ := (IsSplittingField.splits E P).mem_range_of_isRoot
    (Polynomial.map_ne_zero (X_pow_sub_C_ne_zero (NeZero.pos n) (x : F))) hr
  change i t = b at ht
  have ht' : t ^ n = algebraMap F E (x : F) := by
    apply i.injective
    change i (t ^ n) = i (algebraMap F E (x : F))
    rw [map_pow, ht, hb, AlgHom.commutes]
  have ht0 : t ≠ 0 := by
    intro h
    rw [h, zero_pow (NeZero.ne n)] at ht'
    exact (_root_.map_ne_zero (algebraMap F E)).mpr x.ne_zero ht'.symm
  exact ⟨i, Units.mk0 t ht0, ht, ht'⟩

variable [CharZero F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

set_option maxHeartbeats 1200000 in
private theorem sign_even (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    (hζ : (primitiveRoots n F).Nonempty) (x : Fˣ) [IsSplittingField F E (X ^ n - C (x : F))]
    (h₂ : valuation F (2 : F) = 1) (t : Eˣ) (ht : (t : E) ^ n = algebraMap F E (x : F))
    (hx : valuation F (x : F) = 1) (he : Even (finrank F E)) (χ : Fˣ →* ℂˣ)
    (hk : χ.ker = normSubgroup F E) (hi : χ.ker.index = finrank F E)
    (hu : ∀ y : Fˣ, valuation F (y : F) = 1 → χ y = 1)
    (g : GeneralLinear r F) (hg : IsRegularElliptic g) (hR : kpRootSumDiscriminant g.val ≠ 0)
    (i : E →ₐ[F] AdjoinRoot g.val.charpoly)
    (v : AdjoinRoot g.val.charpoly) (hv : AdjoinRoot.root g.val.charpoly = i t * v ^ 2) :
    ((kpStarSign g : ℤ) : ℂ) = (χ (Units.mk0 _ hR) : ℂ) := by
  let P := g.val.charpoly
  let K := AdjoinRoot P
  let : Fact (Irreducible P) := ⟨hg.2⟩
  let : FiniteDimensional F K := (AdjoinRoot.powerBasis hg.2.ne_zero).finite
  let : Algebra E K := i.toRingHom.toAlgebra
  have : IsScalarTower F E K := IsScalarTower.of_algHom i
  have : FiniteDimensional E K := FiniteDimensional.right F E K
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  have := FiniteExtension.isLocalField F E
  have := charZero_of_injective_algebraMap (algebraMap F E).injective
  have : ValuativeExtension F E := ⟨FiniteExtension.algebraMap_vle_iff F E⟩
  let := FiniteExtension.normedField E K
  let := FiniteExtension.valuativeRel E K
  have := FiniteExtension.isLocalField E K
  have := charZero_of_injective_algebraMap (algebraMap E K).injective
  have hd : finrank F K = r := by
    rw [(AdjoinRoot.powerBasis hg.2.ne_zero).finrank, AdjoinRoot.powerBasis_dim,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  obtain ⟨hxN,hyN⟩ := root_norms g hg
  let a := AdjoinRoot.root P
  let b := (-1) ^ r * aeval (-a) P / (2 * a)
  have ha : a ≠ 0 := fun h => g.det_ne_zero (by rw [← hxN, show AdjoinRoot.root P = 0 from h,
    Algebra.norm_zero])
  have hb : b ≠ 0 := by
    intro h
    apply pow_ne_zero 2 hR
    change Algebra.norm F b = _ at hyN
    rw [← hyN,h,Algebra.norm_zero]
  let A : Kˣ := Units.mk0 a ha
  let Y : Kˣ := Units.mk0 b hb
  let R : Fˣ := Units.mk0 _ hR
  have hsign := EllipticStar.sign_eval g hg.2 K hd A Y R
    (show aeval a P = 0 from (AdjoinRoot.aeval_eq _).trans AdjoinRoot.mk_self) rfl rfl
  have hv0 : v ≠ 0 := by intro h; apply ha; rw [show a = i t * v ^ 2 from hv,h]; simp
  have hA : A = Units.map (algebraMap E K).toMonoidHom t * Units.mk0 v hv0 ^ 2 := Units.ext hv
  rw [hA, hilbertSymbol_mul_left, hilbertSymbol_sq_left, mul_one, hilbertSymbol_comm,
    hilbert_norm, hilbertSymbol_comm (normUnits E K Y) t] at hsign
  let w := normUnits E K Y
  have hw : normUnits F E w = R ^ 2 := Units.ext (Algebra.norm_norm.trans hyN)
  have hχR : χ (R ^ 2) = 1 := by
    rw [← MonoidHom.mem_ker, hk]
    exact ⟨w,hw⟩
  have vt : valuation E (t : E) = 1 := by
    apply (pow_eq_one_iff_of_nonneg zero_le (NeZero.ne n)).mp
    rw [← map_pow, ht]
    have h : valuation F (normUnits F E (Units.map (algebraMap F E).toMonoidHom x) : F) = 1 := by
      change valuation F (Algebra.norm F (algebraMap F E (x : F))) = 1
      rw [Algebra.norm_algebraMap, map_pow, hx, one_pow]
    exact (norm_valuation_one _).mp h
  obtain ⟨m,hm⟩ := he.two_dvd
  rw [hsign]
  exact normCharacterSign h₂ m hm χ (hi.trans hm) hu t w R hw hχR vt
    (kummerGeneratorNorm hζ x t inferInstance ht m hm)

set_option maxHeartbeats 1600000 in
private theorem character_sign (hζ : (primitiveRoots n F).Nonempty)
    (hn : n.Coprime (residueChar F)) (g s u : GeneralLinear (r+1) F) (x : Fˣ)
    (hj : IsTopologicalJordanDecomposition (residueChar F) g s u)
    (hs : s ∈ integralSubgroup (Fin (r+1)) (valuation F).integer)
    (hu : u ∈ integralSubgroup (Fin (r+1)) (valuation F).integer)
    (hg : IsRegularElliptic g) (hr : IsRegularSemisimple (g ^ n))
    (hsx : s.val ^ n = algebraMap F _ x) (hx : valuation F (x : F) = 1)
    (χ : Fˣ →* ℂˣ) (hk : χ.ker = normSubgroup F (radicalField F n (x : F)))
    (hχ : ∀ y : Fˣ, valuation F (y : F) = 1 → χ y = 1) :
    ∃ hR : Even χ.ker.index → kpRootSumDiscriminant g.val ≠ 0,
      (if Even n then ((kpStarSign g : ℤ) : ℂ) else 1) =
        if he : Even χ.ker.index then (χ (Units.mk0 _ (hR he)) : ℂ) else 1 := by
  let E := radicalField F n (x : F)
  let : IsAbelianGalois F E := isAbelianGalois_radicalField hζ x
  have hi : χ.ker.index = finrank F E := by rw [hk, kp_norm_index F E]
  let P := g.val.charpoly
  let K := AdjoinRoot P
  let : Fact (Irreducible P) := ⟨hg.2⟩
  let f : K →+* Matrix (Fin (r+1)) (Fin (r+1)) F :=
    Ideal.Quotient.lift (Ideal.span {P}) (aeval g.val).toRingHom (by
      intro q hq
      obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hq
      change aeval g.val (g.val.charpoly * b) = 0
      rw [map_mul, Matrix.aeval_self_charpoly, zero_mul])
  have hf (q : F[X]) : f (AdjoinRoot.mk P q) = aeval g.val q := rfl
  have hfC (a : F) : f (algebraMap F K a) = algebraMap F _ a := (hf (C a)).trans (aeval_C g.val a)
  have hc : Commute s g := by rw [hj.1]; exact (Commute.refl s).mul_right hj.2.1
  obtain ⟨q,hq⟩ := exists_aeval_eq_of_commute_regularElliptic g hg s.val (congrArg Units.val hc.eq)
  have hb : AdjoinRoot.mk P q ^ n = algebraMap F K (x : F) := by
    apply f.injective
    rw [map_pow,hf,hq,hsx,hfC]
  obtain ⟨i,t,hit,ht⟩ := lift_root E K hζ x _ hb
  obtain ⟨hd,a,ha,-⟩ := generator_binomial (t := t) (x := x) hζ ht
  have hne (he : Even χ.ker.index) : Even n := by
    rw [hi] at he
    exact even_iff_two_dvd.mpr (he.two_dvd.trans hd)
  have hR (he : Even χ.ker.index) : kpRootSumDiscriminant g.val ≠ 0 :=
    (kpStarFactorNorms_of_regular_pow (E := AlgebraicClosure F) g (hne he) hr).choose
  refine ⟨hR, ?_⟩
  by_cases hen : Even n
  · rw [ite_eq_left hen]
    have hp := hn.of_dvd_left hen.two_dvd
    have h₂ : valuation F (2 : F) = 1 := by
      simpa using valuation_natCast_eq_one F ((residueChar_prime F).coprime_iff_not_dvd.mp hp.symm)
    by_cases he : Even χ.ker.index
    · rw [dite_eq_left he]
      obtain ⟨v,hv,hv2⟩ := jordan_square hj hu hp
      obtain ⟨p, hvp⟩ := exists_aeval_eq_of_commute_regularElliptic g hg v.val (congrArg Units.val hv.eq)
      apply sign_even E hζ x h₂ t ht hx (hi ▸ he) χ hk hi hχ g hg (hR he) i (AdjoinRoot.mk P p)
      apply f.injective
      have hroot : f (AdjoinRoot.root P) = g.val := (hf X).trans (aeval_X _)
      rw [hroot, map_mul, hit, hf, hq, map_pow, hf, hvp, ← Units.val_pow_eq_pow_val, hv2]
      exact congrArg Units.val hj.1
    · rw [dite_eq_right he]
      have hv : valuation F (determinant g : F) = 1 :=
        (mem_unitGroup_iff_valuation _).1 ((mem_unitGroup_iff_mem_ringOfIntegers _).2
          (determinant_mem_unitSubgroup _ (hj.1.symm ▸ Subgroup.mul_mem _ hs hu)))
      have va : valuation F a = 1 := by
        have heq : a ^ n = (x : F) ^ finrank F E := by
          apply (algebraMap F E).injective
          rw [map_pow, map_pow, ← ha, ← ht, pow_right_comm]
        apply (pow_eq_one_iff_of_nonneg zero_le (NeZero.ne n)).mp
        rw [← map_pow, heq, map_pow, hx, one_pow]
      let z := Units.mk0 a (show a ≠ 0 by intro h; simp [h] at va)
      have hsz : s ^ finrank F E = scalar z := by
        apply Units.ext
        rw [Units.val_pow_eq_pow_val, ← hq, ← hf, ← map_pow, ← hit, ← map_pow, ha,
          AlgHom.commutes, hfC]
        rfl
      rw [hi] at he
      rw [kpJordanOddScalarSign hen hp h₂ g s u hj hv hr z _ va (Nat.not_even_iff_odd.mp he) hsz]
      simp
  · rw [ite_eq_right hen, dite_eq_right (mt hne hen)]

end EllipticStar

local notation "Δ" => kpWeylDiscriminantFactor

/-- The elliptic comparison with the Kummer character on the root-sum discriminant. -/
def KPTameEllipticCharacterUnit (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] (n : ℕ) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (g s u : GeneralLinear d L) (x : Lˣ),
    IsTopologicalJordanDecomposition (residueChar L) g s u →
    s ∈ integralSubgroup (Fin d) (valuation L).integer →
    u ∈ integralSubgroup (Fin d) (valuation L).integer →
    IsRegularElliptic g → IsRegularSemisimple (g ^ n) → IsRegularSemisimple u →
    s.val ^ n = algebraMap L _ x → valuation L (x : L) = 1 → (¬ ∃ y : L, y ^ n = x) →
    ∀ χ : Lˣ →* ℂˣ, χ.ker = normSubgroup L (KummerNorm.radicalField L n (x : L)) →
      (∀ y : Lˣ, valuation L (y : L) = 1 → χ y = 1) →
    ∀ hR : Even χ.ker.index → kpRootSumDiscriminant g.val ≠ 0,
      RelativeUnitComparison (integralSubgroup (Fin d) (valuation L).integer) g u
        (χ.comp determinant) ((Δ u : ℂ) *
          (if he : Even χ.ker.index then (χ (Units.mk0 _ (hR he)) : ℂ) else 1)) (Δ g)

/-- The character form suffices for the elliptic unit comparison. -/
def KPTameEllipticCharacterSign (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) [NeZero n] : Prop :=
  n.Coprime (residueChar F) → (primitiveRoots n F).Nonempty →
  KPTameEllipticCharacterUnit F n → KPTameEllipticUnit F n

theorem kpTameEllipticUnit_of_character {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ} [NeZero n] : KPTameEllipticCharacterSign F n := by
  intro hn hζ H d hd g s u x hj hs hu hg hr hru hsx hx hx' χ hk hχ
  cases d with
  | zero => exact False.elim (Nat.lt_irrefl _ hd)
  | succ r =>
    obtain ⟨hR,h⟩ := EllipticStar.character_sign hζ hn g s u x hj hs hu hg hr hsx hx χ hk hχ
    rw [h]
    exact H _ hd g s u x hj hs hu hg hr hru hsx hx hx' χ hk hχ hR

end Langlands.KazhdanPatterson
