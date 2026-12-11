import Langlands.Covering.CentralCoverSplitExponentPolynomial
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.GroupTheory.CosetCover

/-! Localization of covering split exponents by translation polynomials. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Multiplicative Polynomial
open scoped CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints

universe u v w

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  {E : Type v} [Group E]
  (s : Multiplicative (RealCharacterDual F (fam.P J)) →* E)

local notation "D" => RealCharacterDual F (fam.P J)
local notation "Λ" => ComplexCharacterParameter F (fam.P J)
local notation "root" => fun (a : D) (mu : Λ) => Complex.exp (complexParameterPairing F (fam.P J) mu a)

set_option maxHeartbeats 1300000 in
/-- A split logarithm separates a specified exponent from any finite set of
distinct exponents after applying the exponential. -/
theorem exists_coverSplitParameterSeparatingLog (nu : Λ) (S : Finset Λ) (hn : nu ∉ S) :
    ∃ a : D, ∀ mu ∈ S, root a mu ≠ root a nu := by
  classical
  let r : ParabolicRootPresentation (fam.p J) (fam.l J) (fam.a J) :=
    ⟨⟨fam.T, fam.i, fam.ν, J.val, fam.f J⟩, fam.isCompatible J⟩
  obtain ⟨hlog, hinj⟩ := eisensteinPositiveParameters F G (fam.P J) (fam.M J) (fam.A J)
    (fam.p J) (fam.l J) (fam.a J) r
  let A := fam.positiveSplitComponent J
  let χ (mu : Λ) : A →* ℂˣ := (parameterCharacter F (fam.P J) (mu - nu)).comp A.subtype
  by_contra! h
  have hCover : ⋃ mu ∈ S, (1 : A) • ((χ mu).ker : Set A) = Set.univ := by
    refine Set.eq_univ_of_forall fun a => ?_
    obtain ⟨mu, hm, he⟩ := h (characterLog F (fam.P J) a.val)
    refine Set.mem_iUnion₂.mpr ⟨mu, hm, ?_⟩
    rw [one_smul]
    change χ mu a = 1
    apply Units.ext
    change parameterPower F (fam.P J) (mu - nu) a.val = 1
    have hp : parameterPower F (fam.P J) mu a.val =
        parameterPower F (fam.P J) (mu - nu) a.val * parameterPower F (fam.P J) nu a.val := by
      simp only [parameterPower, ← Complex.exp_add, ← LinearMap.add_apply, ← map_add, sub_add_cancel]
    change parameterPower F (fam.P J) mu a.val = parameterPower F (fam.P J) nu a.val at he
    rw [he] at hp
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hp.symm.trans (one_mul _).symm)
  obtain ⟨mu, hm, hfin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hCover
  let n := (χ mu).ker.index
  have hn₀ : n ≠ 0 := hfin.index_ne_zero
  have htriv (a : A) : parameterPower F (fam.P J) (mu - nu) a.val =
      parameterPower F (fam.P J) 0 a.val := by
    obtain ⟨b, hb⟩ := hlog (((n : ℝ)⁻¹) • characterLog F (fam.P J) a.val)
    change characterLog F (fam.P J) b.val = _ at hb
    have hlogn : characterLog F (fam.P J) (b.val ^ n) = n • characterLog F (fam.P J) b.val :=
      congrArg Multiplicative.toAdd (map_pow (characterLogHom F (fam.P J)) b.val n)
    have hlogpow : characterLog F (fam.P J) (b.val ^ n) = characterLog F (fam.P J) a.val := by
      rw [hlogn, hb, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn₀), one_smul]
    have hker := (χ mu).ker.pow_index_mem b
    rw [MonoidHom.mem_ker] at hker
    have hpow : parameterPower F (fam.P J) (mu - nu) (b.val ^ n) = 1 :=
      congrArg Units.val hker
    unfold parameterPower at hpow ⊢
    rw [hlogpow] at hpow
    rw [hpow, map_zero, LinearMap.zero_apply, Complex.exp_zero]
  have he : mu - nu = 0 := hinj (funext htriv)
  exact hn (sub_eq_zero.mp he ▸ hm)

/-- If every split translation polynomial kills a finite exponent sum, each nonzero
component has one of the proposed exponent labels. -/
def CoverSplitExponentLocalizationStatement {Idx : Type w} (R : Finset Idx) (lab : Idx → Λ)
    (m : Idx → ℕ) (S : Finset Λ) (parts : Λ → E → ℂ) : Prop :=
  have := ‹NumberField F›;
  (∀ mu ∈ S, HasCoverSplitExponent s mu (parts mu)) →
  (∀ a : D, aeval (leftTranslationEnd (s (ofAdd a))) (∏ i ∈ R, (X - C (root a (lab i))) ^ (m i + 1))
    (∑ mu ∈ S, parts mu) = 0) →
  ∀ nu ∈ S, parts nu ≠ 0 → ∃ i ∈ R, nu = lab i

set_option maxHeartbeats 1300000 in
theorem coverSplitExponentLocalization {Idx : Type w} (R : Finset Idx) (lab : Idx → Λ)
    (m : Idx → ℕ) (S : Finset Λ) (parts : Λ → E → ℂ) :
    CoverSplitExponentLocalizationStatement fam J s R lab m S parts := by
  intro hParts hPoly nu hn hnu
  classical
  by_contra! hLab
  let S' := S.erase nu ∪ R.image lab
  have hn' : nu ∉ S' := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_erase.mp h).1 rfl
    · obtain ⟨i, hi, he⟩ := Finset.mem_image.mp h
      exact hLab i hi he.symm
  obtain ⟨a, hSep⟩ := exists_coverSplitParameterSeparatingLog fam J nu S' hn'
  let T := leftTranslationEnd (s (ofAdd a))
  have hD (mu : Λ) (hm : mu ∈ S) : ∃ k, HasCoverSplitExponentOfDegree s mu k (parts mu) := hParts mu hm
  choose! k hk using hD
  let r (mu : Λ) : ℂ[X] := (X - C (root a mu)) ^ (k mu + 1)
  let p : ℂ[X] := ∏ i ∈ R, (X - C (root a (lab i))) ^ (m i + 1)
  let q : ℂ[X] := ∏ mu ∈ S.erase nu, r mu
  have hRoot (mu : Λ) (hm : mu ∈ S) : aeval T (r mu) (parts mu) = 0 :=
    coverSplitExponentPolynomial s mu (k mu) (parts mu) (hk mu hm) a
  have hOthers (mu : Λ) (hm : mu ∈ S) (hne : mu ≠ nu) : aeval T q (parts mu) = 0 := by
    have hmem : mu ∈ S.erase nu := Finset.mem_erase.mpr ⟨hne, hm⟩
    rw [show q = (∏ z ∈ (S.erase nu).erase mu, r z) * r mu from ((S.erase nu).prod_erase_mul r hmem).symm,
      map_mul, Module.End.mul_apply, hRoot mu hm, map_zero]
  have hSum : aeval T (p * q) (∑ mu ∈ S, parts mu) = 0 := by
    rw [mul_comm, map_mul, Module.End.mul_apply]
    change aeval T q (aeval T p (∑ mu ∈ S, parts mu)) = 0
    rw [show aeval T p (∑ mu ∈ S, parts mu) = 0 from hPoly a, map_zero]
  have hSel : aeval T (p * q) (parts nu) = 0 := by
    rw [map_sum, Finset.sum_eq_single nu (fun mu hm hne => ?_) (fun h => (h hn).elim)] at hSum
    · exact hSum
    · rw [map_mul, Module.End.mul_apply, hOthers mu hm hne, map_zero]
  have hCoprime (mu : Λ) (hm : mu ∈ S') (l : ℕ) :
      IsCoprime ((X - C (root a mu)) ^ l) (r nu) :=
    (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (hSep mu hm)).isUnit).pow
  obtain ⟨d, e, he⟩ := (IsCoprime.prod_left (t := R) (fun i hi =>
    hCoprime (lab i) (Finset.mem_union_right _ (Finset.mem_image_of_mem lab hi)) (m i + 1))).mul_left
    (IsCoprime.prod_left (t := S.erase nu) (fun mu hm => hCoprime mu (Finset.mem_union_left _ hm) (k mu + 1)))
  change d * (p * q) + e * r nu = 1 at he
  have hz := congrArg (fun z : ℂ[X] => aeval T z (parts nu)) he
  rw [map_add, LinearMap.add_apply, map_mul, Module.End.mul_apply, hSel, map_zero,
    map_mul, Module.End.mul_apply, hRoot nu hn, map_zero, zero_add, map_one, Module.End.one_apply] at hz
  exact hnu hz.symm

end Langlands.Covering.CentralCover
