import Langlands.Shimura.PEL.HarrisGlobalPrimeLocalRepresentation
import Langlands.Shimura.PEL.HarrisKottwitzPrincipalLevelSmallness
import Langlands.Shimura.PEL.HarrisKottwitzUniformNormalizedDegree
import Langlands.Shimura.PEL.HarrisKottwitzAwayPrincipalLevel
import Langlands.Shimura.PEL.HarrisAuxiliaryPrimeFrames
import Langlands.Global.AdelicLevelModelTransition
import Langlands.Global.FiniteAdeleSplit
import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelRepresentabilityProof

/-! # A moduli problem over `S`-integers uniform in `p` -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open scoped NumberField

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace Langlands.Shimura

open IsDedekindDomain Langlands.Global

section Places

variable {K : Type} [Field K] [NumberField K]

/-- Every rational prime lies in the prime ideal of some finite place of `K`. -/
theorem exists_finitePlace_natCast_mem {ℓ : ℕ} (hℓ : ℓ.Prime) :
    ∃ v : FinitePlace K, (ℓ : 𝓞 K) ∈ v.asIdeal := by
  have hp : Prime (ℓ : ℤ) := Nat.prime_iff_prime_int.mp hℓ
  let q : Ideal ℤ := Ideal.span {(ℓ : ℤ)}
  have hq : q.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  have hq0 : q ≠ ⊥ := mt Ideal.span_singleton_eq_bot.mp hp.ne_zero
  obtain ⟨P, hP, hPe⟩ := q.exists_ideal_over_prime_of_isIntegral_of_isDomain (S := 𝓞 K) (by
    rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ _)]
    exact bot_le)
  have hP0 : P ≠ ⊥ := by
    intro he
    rw [he, Ideal.under_bot] at hPe
    exact hq0 hPe.symm
  refine ⟨⟨P, hP, hP0⟩, ?_⟩
  have hmem : (ℓ : ℤ) ∈ P.under ℤ := by
    rw [hPe]
    exact Ideal.subset_span rfl
  have h' := Ideal.mem_comap.mp hmem
  rwa [map_natCast] at h'

/-- A natural number `ℓ ≠ 0` whose prime ideals all lie at places of `T` is a unit in the
`T`-integers. -/
theorem isUnit_natCast_integer {T : Finset (FinitePlace K)} {ℓ : ℕ} (hℓ : ℓ ≠ 0)
    (hT : ∀ v : FinitePlace K, (ℓ : 𝓞 K) ∈ v.asIdeal → v ∈ T) :
    IsUnit (ℓ : (T : Set (FinitePlace K)).integer K) := by
  have hK : (ℓ : K) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have hv (v : FinitePlace K) (hvT : v ∉ (T : Set (FinitePlace K))) :
      v.valuation K (ℓ : K) = 1 := by
    rw [← map_natCast (algebraMap (𝓞 K) K) ℓ, HeightOneSpectrum.valuation_of_algebraMap,
      HeightOneSpectrum.intValuation_eq_one_iff]
    exact fun h => hvT (hT v h)
  have hmem : (ℓ : K)⁻¹ ∈ (T : Set (FinitePlace K)).integer K := by
    intro v hvT
    rw [map_inv₀, hv v hvT, inv_one]
  refine IsUnit.of_mul_eq_one ⟨(ℓ : K)⁻¹, hmem⟩ (Subtype.ext ?_)
  simp [hK]

variable (K) in
/-- The finite places of `K` whose prime ideal contains the nonzero natural number `a`: a finite
set, since these are the prime factors of the ideal `a 𝒪_K`. -/
def placesDividing (a : ℕ) (ha : a ≠ 0) : Finset (FinitePlace K) :=
  (Set.finite_coe_iff (s := {v : FinitePlace K | (a : 𝓞 K) ∈ v.asIdeal}).mp
    (finite_mem_asIdeal K (a : 𝓞 K) (Nat.cast_ne_zero.mpr ha))).toFinset

theorem mem_placesDividing {a : ℕ} (ha : a ≠ 0) {v : FinitePlace K} :
    v ∈ placesDividing K a ha ↔ (a : 𝓞 K) ∈ v.asIdeal :=
  Set.Finite.mem_toFinset _

/-- For a finite set `B` of positive integers, the finite places whose prime ideal contains an
element of `B` lie in a finite set, namely the places dividing the product of `B`. -/
theorem exists_finset_forall_natCast_mem (B : Finset ℕ) (hB : 0 ∉ B) :
    ∃ T : Finset (FinitePlace K),
      ∀ ℓ ∈ B, ∀ v : FinitePlace K, (ℓ : 𝓞 K) ∈ v.asIdeal → v ∈ T := by
  have ha : (∏ ℓ ∈ B, ℓ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ hℓ h0 => hB (h0 ▸ hℓ)
  refine ⟨placesDividing K (∏ ℓ ∈ B, ℓ) ha, fun ℓ hℓ v hv => (mem_placesDividing ha).mpr ?_⟩
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun x : ℕ => x) hℓ
  change ((∏ ℓ ∈ B, ℓ : ℕ) : 𝓞 K) ∈ v.asIdeal
  rw [hc, Nat.cast_mul]
  exact v.asIdeal.mul_mem_right _ hv

/-- A prime all of whose prime ideals lie at places of `T` is below `T`. -/
theorem mem_primesBelow_of_forall_natCast_mem {T : Finset (FinitePlace K)} {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hT : ∀ v : FinitePlace K, (ℓ : 𝓞 K) ∈ v.asIdeal → v ∈ T) :
    ℓ ∈ primesBelow K T := by
  obtain ⟨v, hv⟩ := exists_finitePlace_natCast_mem (K := K) hℓ
  exact mem_primesBelow_of_natCast_mem (hT v hv) hℓ hv

end Places

end Langlands.Shimura

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {Φ : (E →+* ℝ) → (K →+* ℂ)}

/-- The integral Harris lattice has rank `2 [E : ℚ] n ^ 2` over `ℤ`. -/
theorem finrank_harrisHodgePELIntegralLattice (D : CentralSimpleUnitaryData E K A n)
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) :
    Module.finrank ℤ (D.harrisHodgePELIntegralLattice C) =
      2 * (Module.finrank ℚ E * n ^ 2) := by
  let : IsScalarTower ℚ E K := IsScalarTower.of_algebraMap_eq fun q =>
    ((algebraMap E K).map_rat_algebraMap q).symm
  have : Module.Finite ℚ A := D.finite_rat
  have hr : Module.finrank ℤ (D.harrisHodgePELIntegralLattice C) = Module.finrank ℚ A := by
    let b := (Module.finBasis ℤ (D.harrisHodgePELIntegralLattice C)).extendOfIsLattice ℚ
    simpa only [Fintype.card_fin] using (Module.finrank_eq_card_basis b).symm
  rw [hr, ← Module.finrank_mul_finrank ℚ K A, ← Module.finrank_mul_finrank ℚ E K,
    D.dimension, Algebra.IsQuadraticExtension.finrank_eq_two E K]
  ac_rfl

end Langlands.Shimura.CentralSimpleUnitaryData

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.Global Langlands.AbelianScheme
open Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.GroupScheme.Tate (Index)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {τ₀ : L →+* ℂ} [Algebra L K]
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}

attribute [local instance] HarrisKottwitzPrimeLocalDatum.withIntegralBasisReferenceLattice

variable (D C P h) in
/-- **A moduli problem over `S`-integers that is uniform in `p`.** The global moduli scheme of
polarized abelian schemes with an action of the Harris order, the determinant condition and a
principal level structure of level `ℓ₀ ^ N` at a fixed prime `ℓ₀ ≥ 3`, over the `T₀`-integers of
`K` for a suitable finite set `T₀` of places, satisfies `IntegralUniformModuliStatement`. -/
theorem integralUniformModuli (compatibility : RelativeFiniteWeilTransitionStatement.{0}) :
    IntegralUniformModuliStatement D C P h compatibility := by
  classical
  dsimp only [IntegralUniformModuliStatement]
  intro _
  -- The determinant polynomial, the auxiliary frame primes and the normalized degree.
  obtain ⟨Tf, f₁, hf₁⟩ := D.exists_integer_integralBasisReflexDeterminant C
  obtain ⟨Taux, hTaux⟩ := PEL.exists_finset_isAuxiliaryFramePrime D C
  obtain ⟨n₀, hn₀, hn₀M⟩ := Tate.exists_natCard_rightRadicalMod_mul_eq
    (D.harrisHodgePELIntegralPairing C) (D.harrisHodgePELIntegralPairing_nondegenerate C)
  obtain ⟨Mc, hMc⟩ : ∃ Mc : ℕ, Mc = Nat.card (Tate.RightRadicalMod
      (fun x y : D.harrisHodgePELIntegralLattice C => D.harrisHodgePELIntegralPairing C x y)
      n₀) := ⟨_, rfl⟩
  obtain ⟨d, hd_eq⟩ : ∃ d : ℕ, d = max 1 (Nat.sqrt Mc) := ⟨_, rfl⟩
  have hd : 0 < d := hd_eq ▸ lt_of_lt_of_le Nat.one_pos (le_max_left _ _)
  -- The level prime and the finite set of places.
  obtain ⟨ℓ₀, hℓ₀, hℓ₀3⟩ : ∃ ℓ : ℕ, ℓ.Prime ∧ 3 ≤ ℓ := ⟨3, Nat.prime_three, le_rfl⟩
  have : Fact ℓ₀.Prime := ⟨hℓ₀⟩
  let B : Finset ℕ := (insert ℓ₀ (Taux ∪ n₀.primeFactors ∪ d.primeFactors)).filter Nat.Prime
  have hB0 : (0 : ℕ) ∉ B := fun h0 => Nat.not_prime_zero (Finset.mem_filter.mp h0).2
  have hmemB (ℓ : ℕ) (hℓ : ℓ.Prime) (hl : ℓ = ℓ₀ ∨ ℓ ∈ Taux ∨ ℓ ∣ n₀ ∨ ℓ ∣ d) : ℓ ∈ B := by
    refine Finset.mem_filter.mpr ⟨?_, hℓ⟩
    rcases hl with hl | hl | hl | hl
    · exact hl ▸ Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_left _ hl))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hℓ, hl, hn₀.ne'⟩)))
    · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Nat.mem_primeFactors.mpr ⟨hℓ, hl, hd.ne'⟩))
  have hBprime (ℓ : ℕ) (hℓ : ℓ ∈ B) : ℓ.Prime := (Finset.mem_filter.mp hℓ).2
  obtain ⟨TB, hTB⟩ := exists_finset_forall_natCast_mem (K := K) B hB0
  let T₀ : Finset (Global.FinitePlace K) := Tf ∪ TB
  have hfT : Tf ⊆ T₀ := Finset.subset_union_left
  have hB (ℓ : ℕ) (hℓ : ℓ ∈ B) (v : Global.FinitePlace K) (hv : (ℓ : 𝓞 K) ∈ v.asIdeal) :
      v ∈ T₀ :=
    Finset.mem_union_right _ (hTB ℓ hℓ v hv)
  have hBu (ℓ : ℕ) (hℓ : ℓ ∈ B) :
      IsUnit ((ℓ : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K) :=
    isUnit_natCast_integer (hBprime ℓ hℓ).ne_zero (hB ℓ hℓ)
  have hBp (ℓ : ℕ) (hℓ : ℓ ∈ B) : ℓ ∈ primesBelow K T₀ :=
    mem_primesBelow_of_forall_natCast_mem (hBprime ℓ hℓ) (hB ℓ hℓ)
  have hℓ₀B : ℓ₀ ∈ B := hmemB ℓ₀ hℓ₀ (Or.inl rfl)
  -- The determinant polynomial over the `T₀`-integers.
  let f : MvPolynomial (D.IntegralBasisIndex C) ((T₀ : Set (Global.FinitePlace K)).integer K) :=
    MvPolynomial.map (numberFieldSIntegersMap K hfT) f₁
  have hf : MvPolynomial.map ((T₀ : Set (Global.FinitePlace K)).integer K).toSubring.subtype f =
      D.integralBasisReflexDeterminant C := by
    rw [← hf₁, MvPolynomial.map_map]
    rfl
  -- The primes at which frames are imposed.
  let T' : Finset Nat.Primes := B.subtype Nat.Prime
  have hT'u : ∀ ℓ ∈ T', IsUnit (((ℓ : ℕ) : ℕ) : (T₀ : Set (Global.FinitePlace K)).integer K) :=
    fun ℓ hℓ => hBu ℓ (Finset.mem_subtype.mp hℓ)
  have hT' : ∀ ℓ : Nat.Primes, ℓ ∉ T' → IsAuxiliaryFramePrime D C ℓ ∧ ¬ (ℓ : ℕ) ∣ d := by
    intro ℓ hℓ
    have hℓB : (ℓ : ℕ) ∉ B := fun h => hℓ (Finset.mem_subtype.mpr h)
    exact ⟨hTaux ℓ fun h => hℓB (hmemB ℓ ℓ.prop (Or.inr (Or.inl h))),
      fun h => hℓB (hmemB ℓ ℓ.prop (Or.inr (Or.inr (Or.inr h))))⟩
  -- The fine moduli scheme of level `ℓ₀ ^ N`.
  have hg : 0 < Module.finrank ℚ E * n ^ 2 :=
    Nat.mul_pos Module.finrank_pos (pow_pos (lt_trans Nat.zero_lt_one D.rank_gt_one) 2)
  obtain ⟨N₁, hN₁⟩ := exists_affineFineModuli (R := (T₀ : Set (Global.FinitePlace K)).integer K)
    (P := P) (g := Module.finrank ℚ E * n ^ 2) (d := d) largeLevelRepresentability (hd := hd) hg
  let N : ℕ := N₁ + (cubicProjectiveDimension (Module.finrank ℚ E * n ^ 2) d + 1) *
    (6 ^ (Module.finrank ℚ E * n ^ 2) * d * Nat.factorial (Module.finrank ℚ E * n ^ 2)) + 1
  have hNpow : N < ℓ₀ ^ N := Nat.lt_pow_self (by omega)
  have hN0 : N ≠ 0 := by omega
  have hLarge : (cubicProjectiveDimension (Module.finrank ℚ E * n ^ 2) d + 1) *
      (6 ^ (Module.finrank ℚ E * n ^ 2) * d * Nat.factorial (Module.finrank ℚ E * n ^ 2)) <
        ℓ₀ ^ N := by omega
  have h3 : 3 ≤ ℓ₀ ^ N := le_trans hℓ₀3 (Nat.le_self_pow hN0 ℓ₀)
  have hunitN : IsUnit ((Int.castRingHom ((T₀ : Set (Global.FinitePlace K)).integer K))
      ((ℓ₀ ^ N : ℕ) : ℤ)) := by
    simpa using (hBu ℓ₀ hℓ₀B).pow N
  obtain ⟨M⟩ := hN₁ (m := ℓ₀ ^ N) (by omega) h3 (IsLocalization.Away.lift _ hunitN)
  -- The reference basis of the integral Harris lattice.
  let b : Fin (2 * (Module.finrank ℚ E * n ^ 2)) → A := fun i =>
    (Module.finBasis ℤ (D.harrisHodgePELIntegralLattice C)
      ((finCongr (D.finrank_harrisHodgePELIntegralLattice C)).symm i) : A)
  refine ⟨T₀, ⟨GlobalModuli.scheme D C f P ℓ₀ N M hd compatibility
      (D.harrisHodgePELIntegralLattice C) T' b, inferInstance⟩, uliftYoneda.{1}.obj _,
    GlobalModuli.scheme_locallyOfFiniteType D C f P ℓ₀ N M hd compatibility _ T' b,
    GlobalModuli.scheme_quasiCompact D C f P ℓ₀ N M hd compatibility _ T' b, ⟨Iso.refl _⟩, ?_⟩
  intro p _ hp hAway Dat _ _ _ hOrder
  -- The place `v₀` of `ℚ` at `ℓ₀`, retained away from `p`.
  have hℓ₀p : ℓ₀ ≠ p := fun he => hp (he ▸ hBp ℓ₀ hℓ₀B)
  have hcop (ℓ : ℕ) (hℓ : ℓ ∈ B) : ℓ.Coprime p :=
    (Nat.coprime_primes (hBprime ℓ hℓ) Fact.out).mpr fun he => hp (he ▸ hBp ℓ hℓ)
  have hT'p : ∀ ℓ ∈ T', (ℓ : ℕ).Coprime p := fun ℓ hℓ => hcop ℓ (Finset.mem_subtype.mp hℓ)
  have hdp : d.Coprime p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr fun hpd => ?_)
    exact hp (hBp p (hmemB p Fact.out (Or.inr (Or.inr (Or.inr hpd)))))
  have hn₀p : n₀.Coprime p := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr fun hpd => ?_)
    exact hp (hBp p (hmemB p Fact.out (Or.inr (Or.inr (Or.inl hpd)))))
  obtain ⟨v₀, hv₀, hw⟩ : ∃ v₀ : PrimeToFinitePlace p,
      (placePrime p v₀ : ℕ) = ℓ₀ ∧ (ℓ₀ : 𝓞 ℚ) ∈ v₀.1.asIdeal := by
    have hnot : (p : 𝓞 ℚ) ∉ (rationalPrimePlace ℓ₀).asIdeal := fun hmem =>
      hℓ₀p (congrArg Subtype.val
        (Rat.HeightOneSpectrum.primesEquiv.symm.injective (eq_rationalPrimePlace p hmem)))
    exact ⟨⟨rationalPrimePlace ℓ₀, hnot⟩,
      congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply _),
      natCast_mem_rationalPrimePlace ℓ₀⟩
  -- The normalized degree index of the datum with the integral basis.
  have hidx : (Dat.withIntegralBasis hOrder hp f hf).IsNormalizedDegreeIndex P hAway
      compatibility d := by
    rw [hd_eq]
    exact (Dat.withIntegralBasis hOrder hp f hf).isNormalizedDegreeIndex_of_natCard_rightRadicalMod
      P hAway compatibility hn₀ hn₀p (M := Mc) fun c hc => (hn₀M c hc).trans hMc.symm
  subst hv₀
  let kI : Index (fun m : ℕ => m.Coprime p) := ⟨(placePrime p v₀ : ℕ) ^ N,
    pow_pos (placePrime p v₀).prop.pos N, (coprime_placePrime p v₀).pow_left N⟩
  have hU : ((Dat.withIntegralBasis hOrder hp f hf).awayPrincipalLevel hAway kI).subgroup =
      (Dat.withIntegralBasis hOrder hp f hf).awayPrincipalCongruence
        ((placePrime p v₀ : ℕ) ^ N) :=
    HarrisKottwitzPrimeLocalDatum.awayPrincipalLevel_subgroup _ hAway kI
  refine ⟨(Dat.withIntegralBasis hOrder hp f hf).awayPrincipalLevel hAway kI,
    (Dat.withIntegralBasis hOrder hp f hf).tameLevelSufficientlySmall_of_awayPrincipalCongruence
      (placePrime p v₀).prop hℓ₀3 v₀ hw (dvd_pow_self _ hN0) hU, ⟨?_⟩⟩
  exact Dat.globalPrimeLocalLevelFunctorIso hOrder hp f hf P hAway compatibility hd hdp hidx v₀ N M
      T' hT'u (hBu _ hℓ₀B) hT'p hT' b rfl hU hg hLarge ≪≫
    (integralLevelFunctorIsoOf
      (WithAwayLevel.classTowerPresheafWithBasisIso (Dat := Dat) (P := P)
        (Dat.integralBasisOrderBasis hOrder)
        (MvPolynomial.map (integerToPrimeLocal K T₀ p hp) f)
        (Dat.integralBasisDeterminant_map hOrder hp f hf) hAway compatibility) _).symm

variable (D C P h) in
/-- **The global model over `S`-integers.** The representing scheme of the uniform moduli problem
`integralUniformModuli` is a model over `S`-integers in the sense of
`IntegralGlobalModelStatement`. -/
theorem integralGlobalModel (compatibility : RelativeFiniteWeilTransitionStatement.{0}) :
    IntegralGlobalModelStatement D C P h compatibility :=
  integralGlobalModel_of_uniformModuli D C P h compatibility
    (integralUniformModuli D C P h compatibility)

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
