# Proof of the detection of powers of S-units

The theorem `Langlands.KazhdanPatterson.kpSUnitPowerDetection` proves
`KPSUnitPowerDetectionStatement` at its universe parameter `u`:

```lean
theorem kpSUnitPowerDetection : KPSUnitPowerDetectionStatement.{u}
```

**The statement.** `K` is a totally complex number field containing a primitive `n`-th root of
unity, `n ≠ 0`, and `S` is a finite set of finite places of `K` such that the ring of `S`-integers
`Set.integer (S : Set (FinitePlace K)) K` is a principal ideal ring and every finite place outside
`S` is tame for `n`, that is `Sum.inl v ∈ kpNumberFieldTamePlaces n` (the `v`-adic absolute value
of `n` is one). For an `S`-unit `e ∈ sUnits K S`, the statement says that the image of `e` in
`K_vˣ` lies in `localPowers v n` for every `v ∈ S` if and only if `e = b ^ n` for some
`b ∈ sUnits K S`. The image of `e` is the `v`-coordinate `ideleCoordinate v` of the principal
idèle `NumberField.IdeleGroup.unitEmbedding (𝓞 K) K e`.

## Helper lemmas

```lean
theorem mem_powMonoidHom_range_of_isTotallyComplex {K : Type u} [Field K] [NumberField K]
    [NumberField.IsTotallyComplex K] (n : ℕ) [NeZero n] (w : NumberField.InfinitePlace K)
    (x : w.Completionˣ) :
    x ∈ (powMonoidHom n : w.Completionˣ →* w.Completionˣ).range

theorem valuation_natCast_eq_one_of_mem_kpNumberFieldTamePlaces {K : Type u} [Field K]
    [NumberField K] (n : ℕ) (v : FinitePlace K)
    (hv : Sum.inl v ∈ kpNumberFieldTamePlaces (K := K) n) :
    v.valuation K (n : K) = 1
```

- `mem_powMonoidHom_range_of_isTotallyComplex`: every place `w` of a totally complex field is
  complex (`NumberField.IsTotallyComplex.isComplex`), so its completion is isomorphic to `ℂ`
  (`NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex`). In `ℂ` the image of `x`
  has an `n`-th root (`IsAlgClosed.exists_pow_nat_eq`), nonzero because `x` is a unit, and its
  preimage is an `n`-th root of `x`.
- `valuation_natCast_eq_one_of_mem_kpNumberFieldTamePlaces`: membership in
  `kpNumberFieldTamePlaces n` is `NumberField.HeightOneSpectrum.adicAbv K v n = 1` by definition.
  This absolute value is `WithZeroMulInt.toNNReal` of the valuation, with base the absolute norm
  of `v`, which is `> 1` (`NumberField.HeightOneSpectrum.adicAbv_def`,
  `NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal`), and `toNNReal` takes the value `1`
  only at `1` (`WithZeroMulInt.toNNReal_eq_one_iff`).

## Proof

*Local powers at `S` imply a global power.* The theorem
`Langlands.ClassFieldTheory.Global.SUnitPowerDetection.exists_pow_eq_of_mem_localPowers` gives
`c ∈ Kˣ` with `c ^ n = e`, from these inputs:

- the primitive `n`-th root of unity and the principality of the `S`-integers, as given;
- `v.valuation K n = 1` for every finite place `v ∉ S`, by
  `valuation_natCast_eq_one_of_mem_kpNumberFieldTamePlaces`;
- `e` is an `S`-unit: `sUnits K S` is the subgroup `Set.unit` of Mathlib;
- `e` is an `n`-th power at every archimedean place, by
  `mem_powMonoidHom_range_of_isTotallyComplex`;
- `e` is an `n`-th power at every `v ∈ S`: this is the hypothesis, after rewriting the
  coordinate of the principal idèle as the image of `e` under `algebraMap K (v.adicCompletion K)`
  (`Langlands.ClassFieldTheory.Global.ideleCoordinate_unitEmbedding`); `localPowers v n` is by
  definition the range of `x ↦ x ^ n` on `(v.adicCompletion K)ˣ`.

That theorem is proved by global class field theory: `K(ⁿ√e) / K` is abelian, unramified at
every place and split at `S`, and since the ring of `S`-integers is principal its idèle-class
norm group is everything, so the extension is trivial; see its page.

The root `c` is an `S`-unit. For `v ∉ S` the valuation `v(c) ∈ ℤᵐ⁰` is nonzero and satisfies
`v(c) ^ n = v(e) = 1`. Writing `v(c) = exp m` (`WithZero.exp_log`), this says `n • m = 0`, so
`m = 0` since `n ≠ 0`, and `v(c) = 1`. Hence `c` defines `b ∈ sUnits K S` with `b ^ n = e`.

*A global power is a local power.* If `e = b ^ n`, then at `v ∈ S` the coordinate of the principal
idèle of `e` is the `n`-th power of the coordinate of the principal idèle of `b`, because
`ideleCoordinate v` and `unitEmbedding` are homomorphisms (`map_pow`, `Subgroup.coe_pow`); this
is membership in `localPowers v n` (`Langlands.ClassFieldTheory.Global.mem_localPowers_iff`).

## Sources

The theorem is an arithmetic lemma for the adjustment of the local quasicharacters at the places
of \(S\) in D. A. Kazhdan, S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984),
§II.3, p. 129 (https://www.numdam.org/item/PMIHES_1984__59__35_0/), under the hypotheses of p. 128
there: the field is totally imaginary, the finite set \(S\) of places contains the finite places
dividing \(n\), and assumption (A) makes the ring of \(S\)-integers principal. The Introduction
(p. 35) assumes that the field contains the \(n\)-th roots of unity. The argument on p. 129 uses
two groups of \(S\)-units, introduced separately: the group \(U_n\) of \(S\)-units that are
\(n\)-th powers in the completion at every place of \(S\), and the group of \(n\)-th powers of
\(S\)-units. The theorem says that under these hypotheses the two groups are equal.

The proof here follows the route described on the page of `KPSUnitPowerDetectionStatement`:
adjoin an `n`-th root, use Kummer theory and class field theory to show that the extension is
trivial, and check that the global root is an `S`-unit. The class field theory is used in its
norm-index form, through the module `Langlands.ClassFieldTheory.Global.SUnitPowerDetection`,
rather than through the Hilbert class field.
