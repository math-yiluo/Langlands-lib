# Global `n`-th roots of `S`-units from local `n`-th roots

Module `Langlands.ClassFieldTheory.Global.SUnitPowerDetection`, name space
`Langlands.ClassFieldTheory.Global.SUnitPowerDetection`. This file belongs to the Library. It
proves, with the global class field theory of the NYLL library (the copy under `Nyll/`), a Hasse
principle for `n`-th powers of `S`-units, stated in Mathlib's vocabulary.

Let `K` be a number field containing a primitive `n`-th root of unity and `S` a finite set of
finite places of `K` such that

- the ring of `S`-integers `S.integer K` is a principal ideal ring, and
- `n` has valuation one at every finite place outside `S`.

Then an `S`-unit `b` that is an `n`-th power in the completion of `K` at every archimedean place
and at every place of `S` is the `n`-th power of an element of `Kˣ`. Equivalently, under these
hypotheses the map from `U_S / U_S^n` to the product of the local groups `K_vˣ / K_vˣⁿ` over the
archimedean places and the places of `S` is injective. In the proof, the local conditions make
`K(ⁿ√b) / K` an abelian extension that is unramified at every place and in which the places of
`S` split completely, and the principality of the `S`-integers forces such an extension to be
trivial.

## Main declarations

```lean
theorem supportedAt_sup_principalSubgroup_eq_top (S : Set (HeightOneSpectrum (𝓞 K)))
    (hS : IsPrincipalIdealRing (S.integer K)) :
    _root_.IdeleGroup.supportedAt (K := K) S ⊔ _root_.IdeleGroup.principalSubgroup K = ⊤

theorem exists_pow_eq_of_mem_localPowers (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (hS : IsPrincipalIdealRing ((S : Set (HeightOneSpectrum (𝓞 K))).integer K))
    (hn : ∀ v ∉ S, v.valuation K (n : K) = 1)
    (b : Kˣ) (hb : b ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (hinf : ∀ w : NumberField.InfinitePlace K,
      Units.map (algebraMap K w.Completion).toMonoidHom b ∈
        (powMonoidHom n : w.Completionˣ →* w.Completionˣ).range)
    (hfin : ∀ v ∈ S,
      Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom b ∈
        (powMonoidHom n : (v.adicCompletion K)ˣ →* (v.adicCompletion K)ˣ).range) :
    ∃ c : Kˣ, c ^ n = b
```

Both are for `{K : Type u} [Field K] [NumberField K]`, in any universe.

- `supportedAt_sup_principalSubgroup_eq_top` is stated for NYLL's idèle group
  `_root_.IdeleGroup K` (the product of the units of the infinite adèle ring and the restricted
  product of the `(v.adicCompletion K)ˣ` with respect to the units of the valuation rings), its
  subgroup `_root_.IdeleGroup.supportedAt S` of idèles that are units at every finite place
  outside `S`, and its subgroup of principal idèles. It says: if the ring of `S`-integers is
  principal, every idèle is the product of an idèle that is a unit outside `S` and a principal
  idèle. It is the input that replaces, in the proof below, NYLL's enlargement of `S` by
  `IdeleGroup.sufficientlyLargeFiniteSet`.
- `exists_pow_eq_of_mem_localPowers` is the Hasse principle above. The hypotheses are in Mathlib's
  notions: `S`-units are `Set.unit`, valuations are `HeightOneSpectrum.valuation`, the completions
  are `HeightOneSpectrum.adicCompletion` and `NumberField.InfinitePlace.Completion`, and
  "`b` is an `n`-th power there" is membership of the image of `b` in the range of `x ↦ x ^ n`
  on units. This range at a finite place is the Library's
  `Langlands.ClassFieldTheory.Global.localPowers v n`, by definition. The root `c` is not claimed
  to be an `S`-unit; that follows from `c ^ n = b` because the value group `ℤᵐ⁰` has no torsion,
  and is shown where the theorem is used, in
  `Langlands.KazhdanPatterson.kpSUnitPowerDetection`.

## Proofs

`supportedAt_sup_principalSubgroup_eq_top`. Let `a` be an idèle and `T` a finite set of finite
places outside which `a` is a unit (NYLL's `IdeleGroup.exists_finset_supportedAt`). Let `d` be the
finitely supported function with `d v = log ‖a_v‖_v` (the logarithm in `ℤᵐ⁰` of the valuation
`Valued.v (a_v)`) for `v ∈ T` and `0` elsewhere. By
`Langlands.Global.Arithmetic.SIntegerUniformizers.exists_valuation_eq_exp` there is `x ∈ Kˣ` with
`v(x) = exp (d v)` at every finite place `v ∉ S`. Then `a · x⁻¹` (with `x` embedded diagonally,
NYLL's `IdeleGroup.principalIdele`) is a unit at every `v ∉ S`: for `v ∈ T` its valuation is
`Valued.v (a_v) · exp (d v)⁻¹ = 1`, and for `v ∉ T` both `a_v` and `x` are units. The criterion is
Mathlib's `adicCompletionIntegers.mem_units_iff_valued_eq_one`, and the valuation of the image of
`x` in the completion is `v(x)` (`valuedAdicCompletion_eq_valuation'`). So
`a = (a · x⁻¹) · x` lies in the supremum.

`exists_pow_eq_of_mem_localPowers`. The proof is that of NYLL's
`GlobalClassFieldTheory.GlobalClassFields.principalIdelePowerLocalUnitSubgroup_eq_sUnitNthPowers_on_kummerNormSupport`
(`Nyll/ClassFieldTheory/GlobalClassFieldTheory/GlobalClassFields/SUnitKummerNormCore.lean`), which
proves the same conclusion, for the field units that are units outside the set and `n`-th powers
at its places and at the archimedean places, when the set `S` is replaced by the larger set
`sUnitKummerNormSupport n S`: the union of `S`, of `IdeleGroup.sufficientlyLargeFiniteSet` and of
`chosenUnitFiniteSupport` of the field unit given by `n`, a chosen finite set of places that
contains every place dividing `n`. Of that enlargement the proof uses two properties, that every
idèle is a principal idèle times an idèle that is a unit outside the set, and that `n` is a unit
outside the set. Here they come from `supportedAt_sup_principalSubgroup_eq_top` and from the
hypothesis `hn`.

The Lean file carries the source notice of NYLL for the adapted proof (NYLL at commit
`fe40c03df1b2b195053fdd63305571d97c73ce48`; its license and notices are retained at
`licenses/NYLL/LICENSE` and `licenses/NYLL/NOTICE`).

Write `N : ℕ+` for `n`. Let `M = KummerTheory.chosenSimpleKummerExtension K N _ b`, the
subextension of the separable closure of `K` generated by a chosen `n`-th root of `b`. It is
finite (`chosenSimpleKummerExtension_finiteDimensional`) and abelian
(`chosenSimpleKummerExtension_isAbelianGalois`, which uses the primitive `n`-th root of unity).

1. *Places of `S`.* `b` is an `n`-th power in `K_v`, so `v` splits completely in `M`
   (`KummerTheory.chosenSimpleKummerExtension_finitePlaceSplitsCompletely_of_mem_nthPowerSubgroup`),
   and NYLL's chosen local norm subgroup at `v` is everything
   (`chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely`).
2. *Archimedean places.* `b` is an `n`-th power in `K_w`, so the local tensor norm subgroup at `w`
   is everything
   (`KummerTheory.chosenSimpleKummerExtension_infiniteTensorNormSubgroup_eq_top_of_mem_nthPowerSubgroup`).
3. *Finite places outside `S`.* `b` (an `S`-unit, `Set.unit_valuation_eq_one`) and `n` have
   valuation one, so `M / K` is unramified there
   (`KummerTheory.chosenSimpleKummerExtension_chosenFinitePlaceIsUnramified_of_valuation_eq_one`),
   and the local units are norms (`adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup`).
4. *The idèle-class norm is surjective.* Every idèle class is the class of an idèle `u` that is a
   unit outside `S` (`supportedAt_sup_principalSubgroup_eq_top`). By 1–3 each component of `u` is
   a local norm (`finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup`), so `u` is the norm
   of an idèle of `M` (`mem_relativeIdeleNorm_range_iff_localTensorNorms`), and the class of `u` is
   the norm of its class (`RelativeIdeleGroup.Cohomology.ideleClassNorm_mk`).
5. *`M = K`.* The index of the idèle-class norm group of the finite abelian extension `M / K` is
   `[M : K]` (`GlobalClassFieldTheory.Reciprocity.ideleClassNorm_index_eq_finrank_abelian`, read on
   the relative presentation through `ordinaryIdeleClassNorm_range_eq_relative`). By 4 the index
   is one, so `[M : K] = 1` and `algebraMap K M` is bijective
   (`Algebra.finrank_eq_one_iff_bijective_algebraMap`).
6. *The root.* The chosen root `β ∈ M` satisfies `β ^ n = b`
   (`KummerTheory.chosenSimpleKummerRootUnit_pow`). It is the image of some `c ∈ K`, nonzero
   because `β` is, and `c ^ n = b` by injectivity of `algebraMap K M`.

## Declarations used

From the NYLL copy, all reached through the single import
`Nyll.ClassFieldTheory.GlobalClassFieldTheory.GlobalClassFields.SUnitKummerNormCore`: the idèle
group `IdeleGroup`, `IdeleGroup.supportedAt`, `IdeleGroup.mem_supportedAt_iff`,
`IdeleGroup.exists_finset_supportedAt`, `IdeleGroup.principalIdele`, `IdeleGroup.principalSubgroup`,
`IdeleGroup.infiniteComponent`, `IdeleGroup.finiteComponent`, `IdeleClassGroup`;
`KummerTheory.chosenSimpleKummerExtension`, `KummerTheory.chosenSimpleKummerRootUnit` and the
theorems on them named in the proof; `FinitePlaceSplitsCompletely`, `ChosenFinitePlaceIsUnramified`,
`infiniteTensorNormSubgroup`, `localTensorNorm`, `finitePlaceLocalTensorNorm_range_eq_chosenLocalNormSubgroup`,
`chosenFinitePlaceLocalNormSubgroup_eq_top_of_splitsCompletely`,
`adicCompletionIntegerUnits_le_chosenFinitePlaceLocalNormSubgroup`,
`mem_relativeIdeleNorm_range_iff_localTensorNorms`, `RelativeIdeleGroup.norm`,
`RelativeIdeleGroup.principalSubgroup`, `RelativeIdeleGroup.Cohomology.ideleClassNorm`,
`RelativeIdeleGroup.Cohomology.ideleClassNorm_mk`, `ideleClassNorm`,
`ordinaryIdeleClassNorm_range_eq_relative` and
`GlobalClassFieldTheory.Reciprocity.ideleClassNorm_index_eq_finrank_abelian`.

From the Library: `Langlands.Global.Arithmetic.SIntegerUniformizers.exists_valuation_eq_exp`.

From Mathlib: `Set.unit`, `Set.integer`, `Set.unit_valuation_eq_one`,
`IsDedekindDomain.HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one`,
`IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation'`,
`Algebra.finrank_eq_one_iff_bijective_algebraMap`.

## Importing this file

The file imports one module of NYLL, which brings in 812 modules of the copy, and the Library
module `Langlands.Global.Arithmetic.SIntegerUniformizers`. A file that imports it inherits the
global instances and `simp` lemmas of those NYLL modules. The file itself declares no instance and
no `simp` lemma.

## Sources

The theorem is the arithmetic input of the adjustment of local quasicharacters at `S` in the
rank-two example of D. A. Kazhdan, S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984), §II.3, pp. 128–129 (https://www.numdam.org/item/PMIHES_1984__59__35_0/); the Library
states the case used there as `Langlands.KazhdanPatterson.KPSUnitPowerDetectionStatement`. The proof follows NYLL's proof for the
enlarged set of places, as described above.
