import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalDatum
import Langlands.Global.AdelicSpreadEventualSmoothFiberGeometryProof
import Langlands.Global.AdelicSpreadEventualPropernessProof

/-! # Spreading out to prime-local rings of integers -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsDedekindDomain
open scoped NumberField

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Global

variable (K : Type) [Field K] [NumberField K]

/-- The rational primes below the places of a finite set of finite places of `K`: the prime
factors of the absolute norms of their prime ideals. -/
def primesBelow (T : Finset (FinitePlace K)) : Finset ℕ :=
  T.biUnion fun v => (Ideal.absNorm v.asIdeal).primeFactors

variable {K}

theorem primesBelow_mono {S T : Finset (FinitePlace K)} (h : S ⊆ T) :
    primesBelow K S ⊆ primesBelow K T :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- A rational prime contained in the prime ideal of a place of `T` lies in `primesBelow K T`. -/
theorem mem_primesBelow_of_natCast_mem {T : Finset (FinitePlace K)} {v : FinitePlace K}
    (hv : v ∈ T) {p : ℕ} (hp : p.Prime) (hpv : (p : 𝓞 K) ∈ v.asIdeal) :
    p ∈ primesBelow K T := by
  refine Finset.mem_biUnion.2 ⟨v, hv, ?_⟩
  have hne : Ideal.absNorm v.asIdeal ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff]
    exact v.ne_bot
  refine Nat.mem_primeFactors.2 ⟨hp, ?_, hne⟩
  by_contra hdvd
  have hcop : IsCoprime ((p : ℤ) : 𝓞 K) ((Ideal.absNorm v.asIdeal : ℤ) : 𝓞 K) :=
    (Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hdvd)).map
      (Int.castRingHom (𝓞 K))
  obtain ⟨a, b, hab⟩ := hcop
  simp only [Int.cast_natCast] at hab
  apply v.isPrime.ne_top
  rw [Ideal.eq_top_iff_one, ← hab]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hpv)
    (Ideal.mul_mem_left _ _ (Ideal.absNorm_mem v.asIdeal))

variable {p : ℕ} [Fact p.Prime]

/-- An element of `K` that is integral at every place above `p` lies in `𝒪_K ⊗ ℤ_(p)`. -/
theorem mem_range_primeLocalRingOfIntegersToField {x : K}
    (hx : ∀ v : FinitePlace K, (p : 𝓞 K) ∈ v.asIdeal → v.valuation K x ≤ 1) :
    x ∈ (primeLocalRingOfIntegersToField K p).range := by
  obtain ⟨⟨a, b, hb⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) x
  change x * algebraMap (𝓞 K) K b = algebraMap (𝓞 K) K a at hab
  set d := Ideal.absNorm (Ideal.span {b})
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 (Ideal.absNorm_mem (Ideal.span {b}))
  have hd0 : d ≠ 0 := by
    rw [Ne, Ideal.absNorm_eq_zero_iff, Ideal.span_singleton_eq_bot]
    exact nonZeroDivisors.ne_zero hb
  have hdx : (d : K) * x = algebraMap (𝓞 K) K (c * a) := by
    have : (d : K) = algebraMap (𝓞 K) K (c * b) := by rw [hc, map_natCast]
    rw [this, map_mul, map_mul, mul_assoc, mul_comm (algebraMap (𝓞 K) K b) x, hab]
  obtain ⟨e, d', hd'p, hdd'⟩ :=
    Nat.exists_eq_pow_mul_and_not_dvd hd0 p (Fact.out : p.Prime).ne_one
  have hy : (d' : K) * x ∈ (algebraMap (𝓞 K) K).range := by
    apply HeightOneSpectrum.mem_integers_of_valuation_le_one
    intro v
    by_cases hpv : (p : 𝓞 K) ∈ v.asIdeal
    · rw [map_mul]
      refine mul_le_one' ?_ (hx v hpv)
      simpa using v.valuation_le_one (K := K) (d' : 𝓞 K)
    · have h1 : v.valuation K (p : K) = 1 := by
        simpa using (v.valuation_eq_one_iff_notMem (K := K)).2 hpv
      have h2 : v.valuation K ((d : K) * x) ≤ 1 := by
        rw [hdx]
        exact v.valuation_le_one _
      rwa [hdd', Nat.cast_mul, Nat.cast_pow, mul_assoc, map_mul, map_pow, h1, one_pow,
        one_mul] at h2
  obtain ⟨y, hy⟩ := hy
  have hmem : algebraMap ℤ (𝓞 K) (d' : ℤ) ∈
      Algebra.algebraMapSubmonoid (𝓞 K) (Ideal.span {(p : ℤ)}).primeCompl := by
    refine ⟨(d' : ℤ), ?_, rfl⟩
    change (d' : ℤ) ∉ Ideal.span {(p : ℤ)}
    rw [Ideal.mem_span_singleton]
    exact_mod_cast hd'p
  refine ⟨IsLocalization.mk' _ y ⟨_, hmem⟩, ?_⟩
  rw [primeLocalRingOfIntegersToField, IsLocalization.lift_mk'_spec]
  rw [hy]
  simp

variable (K) in
/-- For `p` not below any place of `T`, the inclusion of the `T`-integers of `K` into
`𝒪_K ⊗ ℤ_(p)`. -/
def integerToPrimeLocal (T : Finset (FinitePlace K)) (p : ℕ) [Fact p.Prime]
    (hp : p ∉ primesBelow K T) :
    (T : Set (FinitePlace K)).integer K →+* PrimeLocalRingOfIntegers K p :=
  let f := primeLocalRingOfIntegersToField K p
  let e : PrimeLocalRingOfIntegers K p ≃+* f.range :=
    RingEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h => primeLocalRingOfIntegersToField_injective K p (congrArg Subtype.val h),
        f.rangeRestrict_surjective⟩
  e.symm.toRingHom.comp (Subring.inclusion (S := ((T : Set (FinitePlace K)).integer K).toSubring)
    (T := f.range) fun _ hx => mem_range_primeLocalRingOfIntegersToField fun v hpv =>
      hx v fun hvT => hp (mem_primesBelow_of_natCast_mem hvT (Fact.out : p.Prime) hpv))

@[simp] theorem primeLocalRingOfIntegersToField_integerToPrimeLocal
    {T : Finset (FinitePlace K)} (hp : p ∉ primesBelow K T)
    (x : (T : Set (FinitePlace K)).integer K) :
    primeLocalRingOfIntegersToField K p (integerToPrimeLocal K T p hp x) = x := by
  let f := primeLocalRingOfIntegersToField K p
  let e : PrimeLocalRingOfIntegers K p ≃+* f.range :=
    RingEquiv.ofBijective f.rangeRestrict
      ⟨fun _ _ h => primeLocalRingOfIntegersToField_injective K p (congrArg Subtype.val h),
        f.rangeRestrict_surjective⟩
  exact congrArg Subtype.val (e.apply_symm_apply _)

/-- The inclusions into `𝒪_K ⊗ ℤ_(p)` are compatible with enlarging the set of places. -/
theorem integerToPrimeLocal_comp {S T : Finset (FinitePlace K)} (hST : S ⊆ T)
    (hp : p ∉ primesBelow K T) :
    (integerToPrimeLocal K T p hp).comp (numberFieldSIntegersMap K hST) =
      integerToPrimeLocal K S p (fun h => hp (primesBelow_mono hST h)) := by
  ext x
  apply primeLocalRingOfIntegersToField_injective K p
  simp

/-- A property stable under base change, which holds for the base change of `f` along `b`, holds
for the base change of `f` along `a ≫ b`. -/
theorem overPullbackMap_comp {P : MorphismProperty Scheme.{0}} [P.IsStableUnderBaseChange]
    {S S' S'' : Scheme.{0}} (a : S'' ⟶ S') (b : S' ⟶ S) {X Y : Over S}
    (f : X ⟶ Y) (H : P ((Over.pullback b).map f).left) :
    P ((Over.pullback (a ≫ b)).map f).left := by
  have := MorphismProperty.IsStableUnderBaseChange.respectsIso (P := P)
  have H' := MorphismProperty.overPullbackMap (P := P) a ((Over.pullback b).map f) H
  let e := Over.pullbackComp a b
  refine (P.arrow_mk_iso_iff (Arrow.isoMk ((Over.forget _).mapIso (e.app X))
    ((Over.forget _).mapIso (e.app Y)) ?_)).2 H'
  exact congrArg CommaMorphism.left (e.hom.naturality f).symm

/-- **Spreading out smoothness to prime-local bases.** Let `f : X ⟶ Y` be a morphism of
finite-type schemes over the `S`-integers of `K` whose generic fibre is smooth. Then there is a
finite set `N` of rational primes, containing the primes below `S`, such that for every prime
`p ∉ N` the base change of `f` to `𝒪_K ⊗ ℤ_(p)` is smooth. -/
theorem exists_primesBelow_smooth (S : Finset (FinitePlace K))
    (X Y : Over (Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K))))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (f : X ⟶ Y)
    (hgen : Smooth ((Over.pullback (Spec.map (CommRingCat.ofHom
      ((S : Set (FinitePlace K)).integer K).toSubring.subtype))).map f).left) :
    ∃ N : Finset ℕ, ∃ hN : primesBelow K S ⊆ N, ∀ (p : ℕ) [Fact p.Prime] (hp : p ∉ N),
      Smooth ((Over.pullback (Spec.map (CommRingCat.ofHom
        (integerToPrimeLocal K S p fun h => hp (hN h))))).map f).left := by
  obtain ⟨T, hT⟩ := (numberFieldSpreadEventualSmoothness.{0} K S X Y f).1 hgen
  refine ⟨primesBelow K T.1, primesBelow_mono T.property, fun p _ hp => ?_⟩
  rw [← integerToPrimeLocal_comp T.property hp, CommRingCat.ofHom_comp, Spec.map_comp]
  exact overPullbackMap_comp _ _ f hT

/-- **Spreading out properness to prime-local bases.** Let `f : X ⟶ Y` be a morphism of
finite-type schemes over the `S`-integers of `K` whose generic fibre is proper. Then there is a
finite set `N` of rational primes, containing the primes below `S`, such that for every prime
`p ∉ N` the base change of `f` to `𝒪_K ⊗ ℤ_(p)` is proper. -/
theorem exists_primesBelow_isProper (S : Finset (FinitePlace K))
    (X Y : Over (Spec (CommRingCat.of ((S : Set (FinitePlace K)).integer K))))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] (f : X ⟶ Y)
    (hgen : IsProper ((Over.pullback (Spec.map (CommRingCat.ofHom
      ((S : Set (FinitePlace K)).integer K).toSubring.subtype))).map f).left) :
    ∃ N : Finset ℕ, ∃ hN : primesBelow K S ⊆ N, ∀ (p : ℕ) [Fact p.Prime] (hp : p ∉ N),
      IsProper ((Over.pullback (Spec.map (CommRingCat.ofHom
        (integerToPrimeLocal K S p fun h => hp (hN h))))).map f).left := by
  obtain ⟨T, hT⟩ := (numberFieldSpreadEventualProperness.{0} K S X Y f).1 hgen
  refine ⟨primesBelow K T.1, primesBelow_mono T.property, fun p _ hp => ?_⟩
  rw [← integerToPrimeLocal_comp T.property hp, CommRingCat.ofHom_comp, Spec.map_comp]
  exact overPullbackMap_comp _ _ f hT

end Langlands.Shimura
