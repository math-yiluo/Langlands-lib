import Langlands.Global.Arithmetic.ChebotarevPrimeRealizationProof
import Langlands.Shimura.Unitary.KottwitzGoodPrimesProof
import Langlands.Shimura.Unitary.KottwitzSplitChartMatchingStatement

/-! # Split good primes for a Harris compact open level -/

noncomputable section

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped NumberField

namespace Langlands.Shimura.KottwitzUnramified

open Langlands.Global Langlands.Global.ChebotarevRealization

private theorem inertiaDeg_eq_one_of_identity_frobenius
    (L : Type*) [Field L] [NumberField L] (v : Global.FinitePlace ℚ) (w : Global.FinitePlace L)
    [w.asIdeal.LiesOver v.asIdeal]
    (h : (RingOfIntegers.mapAlgHom (1 : L ≃ₐ[ℚ] L)).IsArithFrobAt w.asIdeal) :
    w.asIdeal.inertiaDeg (𝓞 ℚ) = 1 := by
  let k := 𝓞 ℚ ⧸ v.asIdeal
  let l := 𝓞 L ⧸ w.asIdeal
  let : Field k := Ideal.Quotient.field _
  let : Field l := Ideal.Quotient.field _
  let : Fintype k := Fintype.ofFinite _
  have hFrob : FiniteField.frobeniusAlgHom k l = 1 := by
    ext x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hy := h.mk_apply y
    rw [← w.asIdeal.over_def v.asIdeal, Nat.card_eq_fintype_card] at hy
    exact hy.symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal]
  change Module.finrank k l = 1
  rw [← FiniteField.orderOf_frobeniusAlgHom, hFrob, orderOf_one]

/-- Every finite set of rational primes omits a prime that splits in the given imaginary
quadratic field. -/
theorem exists_splitImaginaryQuadratic_prime_not_mem (L : Type*) [Field L] [NumberField L]
    [Algebra.IsQuadraticExtension ℚ L] [IsTotallyComplex L] (S : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ Harris.IsSplitImaginaryQuadratic p L := by
  classical
  let T := S ∪ (NumberField.discr L).natAbs.primeFactors
  obtain ⟨p, hp, hpT, Q, hQ, hpQ, hf⟩ :=
    NumberField.exists_prime_isArithFrobAt_of_isGalois ℚ L 1 T
  let : Fact p.Prime := ⟨hp⟩
  let : Q.IsMaximal := hQ
  let : Q.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_of_prime_mem p hp Q hpQ
  let w : Global.FinitePlace L := ⟨Q, hQ.isPrime, (Q.bot_lt_of_maximal (RingOfIntegers.not_isField L)).ne'⟩
  let v := rationalPrimePlace p
  let : w.asIdeal.LiesOver v.asIdeal := (liesOver_rationalPrimePlace_iff p w).mpr hpQ
  have hd : ¬ (p : ℤ) ∣ NumberField.discr L := by
    intro hd
    have hn : p ∣ (NumberField.discr L).natAbs := by
      simpa using Int.natAbs_dvd_natAbs.mpr hd
    exact hpT (Finset.mem_union_right S
      (hp.mem_primeFactors hn (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L))))
  have hu : Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal :=
    unramified_of_not_dvd_discr p hp Q hpQ hd
  have he : w.asIdeal.ramificationIdx (𝓞 ℚ) = 1 :=
    Ideal.ramificationIdx_eq_one_iff.mpr hu
  have hf₁ := inertiaDeg_eq_one_of_identity_frobenius L v w
    (relative_frobenius p hp Q (1 : L ≃ₐ[ℚ] L) hf)
  have hcard := Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn
    v.asIdeal (𝓞 L) (L ≃ₐ[ℚ] L)
  rw [Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal (L ≃ₐ[ℚ] L),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.asIdeal (L ≃ₐ[ℚ] L), he, hf₁,
    IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two, mul_one, mul_one]
    at hcard
  have htwo : 1 < (Ideal.primesOver v.asIdeal (𝓞 L)).ncard := hcard.symm ▸ (by decide)
  obtain ⟨P₁, h₁, P₂, h₂, hne⟩ :=
    (Set.one_lt_ncard (IsDedekindDomain.primesOver_finite _ _)).mp htwo
  let : P₁.IsPrime := h₁.1
  let : P₂.IsPrime := h₂.1
  let w₁ : Global.FinitePlace L := ⟨P₁, h₁.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot h₁⟩
  let w₂ : Global.FinitePlace L := ⟨P₂, h₂.1, Ideal.ne_bot_of_mem_primesOver v.ne_bot h₂⟩
  refine ⟨p, hp, fun h => hpT (Finset.mem_union_left _ h),
    Algebra.IsQuadraticExtension.finrank_eq_two (R := ℚ) (S := L), inferInstance,
    w₁, w₂, fun h => hne (congrArg HeightOneSpectrum.asIdeal h), ?_, ?_⟩
  · exact (liesOver_rationalPrimePlace_iff p w₁).mp h₁.2
  · exact (liesOver_rationalPrimePlace_iff p w₂).mp h₂.2

open AdelicFunctoriality CompactOpenLevel

/-- Every finite set of rational primes omits a split good prime of the compact open
level. At that prime the level is the product of a chart level and an away subgroup. -/
theorem exists_splitGoodPrime_not_mem
    {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
    [Field F] [NumberField F] [IsTotallyComplex F]
    [Algebra E F] [Algebra.IsQuadraticExtension E F]
    [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
    [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
    (L : Type*) [Field L] [NumberField L] [IsTotallyComplex L]
    [Algebra.IsQuadraticExtension ℚ L] [Algebra L F]
    (U : CompactOpenLevel D.rationalInvolution.FiniteAdelicPoints) (S : Finset ℕ) :
    ∃ (p : ℕ) (hp : Fact p.Prime), p ∉ S ∧
      IsUnramifiedAt (rationalPrimePlace p) F ∧ KottwitzLocal.IsSplitAbovePrime E F p ∧
      ∃ (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)
        (Kaway : Subgroup (D.rationalInvolution.PrimeToPoints p)),
        U.subgroup.map
            (D.rationalInvolution.finiteAdelicPointsSplit p hp.out.ne_zero).toMulEquiv.toMonoidHom =
          (c.level.comap (D.rationalInvolution.dividingLocalMap p
            ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩).toMonoidHom).prod Kaway := by
  let e := IsScalarTower.toAlgHom ℚ L F
  let L₀ := e.fieldRange
  let : FiniteDimensional ℚ L₀ := e.equivFieldRange.toLinearEquiv.finiteDimensional
  let : NumberField L₀ := ⟨⟩
  let : Algebra.IsQuadraticExtension ℚ L₀ :=
    { finrank_eq_two' := e.equivFieldRange.toLinearEquiv.finrank_eq.symm.trans
        (Algebra.IsQuadraticExtension.finrank_eq_two ℚ L) }
  let : Algebra L L₀ := e.equivFieldRange.toRingHom.toAlgebra
  let : IsTotallyComplex L₀ := isTotallyComplex_of_algebra L L₀
  obtain ⟨T, hT⟩ := kottwitzGoodPrimesCofinite D U
  obtain ⟨p, hp, hpST, hs⟩ := exists_splitImaginaryQuadratic_prime_not_mem L₀ (S ∪ T)
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨v, ⟨hunr, -⟩, Kℓ, Kaway, ⟨-, c, rfl⟩, hprod⟩ :=
    hT p hp (fun h => hpST (Finset.mem_union_right S h))
  obtain rfl : v = ⟨rationalPrimePlace p, natCast_mem_rationalPrimePlace p⟩ :=
    Subtype.ext (eq_rationalPrimePlace p v.2)
  exact ⟨p, ‹Fact p.Prime›, fun h => hpST (Finset.mem_union_left T h), hunr,
    KottwitzLocal.isSplitAbovePrime_of_isSplitImaginaryQuadratic p L₀ hs, c, Kaway, hprod⟩

end Langlands.Shimura.KottwitzUnramified
