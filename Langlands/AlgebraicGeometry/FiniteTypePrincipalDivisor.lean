import Langlands.AlgebraicGeometry.FiniteTypeDomainDimension
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.QuasiFinite.Basic
import Mathlib.RingTheory.Spectrum.Prime.LTSeries
import WeilConjectures.Mathlib.RingTheory.KrullDimension.Polynomial

/-! # Height-one primes on an affine hypersurface over a field -/

universe u

open Ideal Order Algebra

namespace Langlands.AlgebraicGeometry

open SchemeFiberGeometry

private theorem height_eq_under_of_finite_of_normal {R A : Type u}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [CommRing A] [IsDomain A]
    [Algebra R A] [FaithfulSMul R A] [Module.Finite R A]
    (P : Ideal A) [P.IsPrime] : P.height = (P.under R).height := by
  have hstrict : StrictMono (PrimeSpectrum.comap (algebraMap R A)) := by
    intro p q hpq
    change p.asIdeal.under R < q.asIdeal.under R
    refine lt_of_le_of_ne (Ideal.comap_mono hpq.le) ?_
    intro heq
    exact hpq.ne (PrimeSpectrum.ext
      (Algebra.QuasiFinite.eq_of_le_of_under_eq p.asIdeal q.asIdeal hpq.le heq))
  have hlift : ∀ (p : PrimeSpectrum A) (q : PrimeSpectrum R),
      q < PrimeSpectrum.comap (algebraMap R A) p →
        ∃ p' < p, PrimeSpectrum.comap (algebraMap R A) p' = q := by
    intro p q hq
    obtain ⟨P', hP', hprime, hlo⟩ :=
      Ideal.exists_ideal_lt_liesOver_of_lt p.asIdeal (p := q.asIdeal) hq
    exact ⟨⟨P', hprime⟩, hP', PrimeSpectrum.ext hlo.over.symm⟩
  simpa only [← PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.comap_asIdeal] using
    Order.height_eq_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
      hstrict hlift ⟨P, inferInstance⟩

/-- Each maximal ideal of a finite-type domain over a field has height equal to
the transcendence degree of the domain. -/
theorem height_maximal_eq_finiteTypeDomainDimension
    (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (P : Ideal A) [P.IsMaximal] :
    P.height = finiteTypeDomainDimension k A := by
  obtain ⟨n, g, hinj, hfin⟩ := exists_finite_inj_algHom_of_fg k A
  let R := MvPolynomial (Fin n) k
  let : Algebra R A := g.toRingHom.toAlgebra
  have : IsScalarTower k R A := IsScalarTower.of_algebraMap_eq' g.comp_algebraMap.symm
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective R A).mpr hinj
  have : Module.Finite R A := (RingHom.finite_algebraMap).mp hfin
  have hm : (P.under R).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal P
  rw [height_eq_under_of_finite_of_normal (R := R) P,
    MvPolynomial.height_eq_of_isMaximal n]
  have ht := trdeg_add_eq k R (A := A)
  rw [trdeg_eq_zero (R := R) (A := A), add_zero, MvPolynomial.trdeg_of_isDomain] at ht
  have hn : n = finiteTypeDomainDimension k A := by
    simpa [finiteTypeDomainDimension] using congrArg Cardinal.toNat ht
  rw [hn]

/-- The dimension of a prime quotient is the coheight of its prime. -/
theorem ringKrullDim_quotient_eq_coheight {A : Type u} [CommRing A]
    (p : PrimeSpectrum A) : ringKrullDim (A ⧸ p.asIdeal) = Order.coheight p := by
  let e : PrimeSpectrum (A ⧸ p.asIdeal) ≃o Set.Ici p :=
    p.asIdeal.primeSpectrumQuotientOrderIsoZeroLocus
  exact (Order.krullDim_eq_of_orderIso e).trans (Order.coheight_eq_krullDim_Ici p).symm

/-- A nonzero nonunit on an affine integral finite-type scheme over a field
vanishes at a height-one point whose residue field loses at most one
transcendence degree. -/
def FiniteTypePrincipalDivisorStatement : Prop :=
  ∀ (k A : Type u) [Field k] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A]
    (a : A), a ≠ 0 → ¬IsUnit a →
      ∃ p : PrimeSpectrum A, a ∈ p.asIdeal ∧ p.asIdeal.height = 1 ∧
        Algebra.trdeg k A ≤ Algebra.trdeg k (A ⧸ p.asIdeal) + 1

/-- A chain of maximal length can be made to meet the hypersurface at its
first prime of height one. -/
theorem finiteTypePrincipalDivisor : FiniteTypePrincipalDivisorStatement.{u} := by
  intro k A _ _ _ _ _ a ha₀ hau
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  obtain ⟨m, hm, ham⟩ :=
    (Ideal.span {a}).exists_le_maximal (Ideal.span_singleton_eq_top.not.mpr hau)
  have hm0 : m ≠ ⊥ := fun h ↦ ha₀ (by
    simpa [h] using ham (Ideal.mem_span_singleton_self a))
  let n := finiteTypeDomainDimension k A
  let x : PrimeSpectrum A := ⟨m, hm.isPrime⟩
  have hmheight : m.height = n := height_maximal_eq_finiteTypeDomainDimension k A m
  have hmx : Order.height x = n := by
    rw [← PrimeSpectrum.height_eq_orderHeight]
    exact hmheight
  have hn : 0 < n := Nat.pos_of_ne_zero fun h ↦ hm0
    (Ideal.height_eq_zero_iff_eq_bot.mp (by rw [hmheight, h, Nat.cast_zero]))
  obtain ⟨s, hsx, hsn⟩ := Order.exists_series_of_height_eq_coe x hmx
  have hma := ham (Ideal.mem_span_singleton_self a)
  obtain ⟨t, hta, hst, _, hmt⟩ := PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last s
    (by simpa [hsx, x] using hma)
  have htlen : t.length = n := hst.symm.trans hsn
  have htlast : Order.height t.last = n := by rw [← hmt, hsx, hmx]
  let p := t 1
  have hp : p.asIdeal.height = 1 := by
    rw [PrimeSpectrum.height_eq_orderHeight]
    have ht : (t.length : ℕ∞) = Order.height t.last := by rw [htlen, htlast]
    have hi : (1 : Fin (t.length + 1)).val = 1 := by
      rw [Fin.one_eq_mk_of_lt (by omega)]
    simpa only [hi, Nat.cast_one] using Order.height_eq_index_of_length_eq_height_last ht 1
  have htne : t.length ≠ 0 := by omega
  have htail : ((n - 1 : ℕ) : ℕ∞) ≤ Order.coheight p := by
    simpa only [RelSeries.tail_length, RelSeries.head_tail, htlen, p] using
      (Order.length_le_coheight_head (p := t.tail htne))
  let d := finiteTypeDomainDimension k (A ⧸ p.asIdeal)
  have hd : ringKrullDim (A ⧸ p.asIdeal) = (d : WithBot ℕ∞) :=
    ringKrullDim_eq_finiteTypeDomainDimension k _
  have hnd : n - 1 ≤ d := by
    have h := WithBot.coe_le_coe.mpr htail
    rw [← ringKrullDim_quotient_eq_coheight p, hd] at h
    exact_mod_cast h
  have hnat : n ≤ d + 1 := by omega
  refine ⟨p, hta, hp, ?_⟩
  have hntr : (n : Cardinal) = Algebra.trdeg k A :=
    Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType
  have hdtr : (d : Cardinal) = Algebra.trdeg k (A ⧸ p.asIdeal) :=
    Cardinal.cast_toNat_of_lt_aleph0 trdeg_lt_aleph0_of_finiteType
  rw [← hntr, ← hdtr]
  exact_mod_cast hnat

end Langlands.AlgebraicGeometry
