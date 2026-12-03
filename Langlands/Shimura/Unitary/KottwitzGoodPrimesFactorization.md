# Factorization of a finite adelic representation at Kottwitz good primes

The module `Langlands.Shimura.Unitary.KottwitzGoodPrimesFactorization` (namespace
`Langlands.Shimura.KottwitzUnramified`) proves that, for the unitary similitude group `G` of
Kottwitz's data, an admissible and absolutely irreducible representation `π_f` of `G(𝔸_f)`
factors as `π_{p₀} ⊗ π^{p₀}` at almost every prime `p₀`, over its field of definition. It
derives this from two statements of the Library, which it takes as hypotheses and does not
prove:

- `KottwitzGoodPrimesCofiniteStatement σ` (module
  `Langlands.Shimura.Unitary.KottwitzGoodPrimesStatement`): for every compact open subgroup
  `J` of `G(𝔸_f)`, all but finitely many primes are Kottwitz good primes for `J`
  (`IsKottwitzGoodPrime`);
- `UnramifiedChartHeckeCommutativeStatement σ.toSecondKindInvolution n` (module
  `Langlands.Shimura.Unitary.UnramifiedChartHeckeStatement`): at a place where the CM field is
  unramified, the Hecke algebra `LevelHecke.LevelHeckeAlgebra R c.level` of the level of a
  standard unramified chart `c` is commutative for every commutative ring `R`.

The local factorization step is `Langlands.HeckeFactorization.exists_equiv_tprod_of_forall`
(module `Langlands.Representation.Smooth.Factorization.HeckeCommutativeFactorization`).

## Main theorem

`exists_goodPrimes_factorization σ hG1 hG2 U k πf hadm hirr`. Let `E` be a totally real
number field, `F` a totally imaginary quadratic extension of `E`, `A` a `ℚ`-algebra, finite
over `ℚ`, with the tower `ℚ → E → F → A`, and `σ : CentralSimpleUnitaryData E F A n`; write
`G(𝔸_f)` for `σ.rationalInvolution.FiniteAdelicPoints`. Let

- `hG1` be a proof of `KottwitzGoodPrimesCofiniteStatement σ`, and `hG2` one of
  `UnramifiedChartHeckeCommutativeStatement σ.toSecondKindInvolution n` with all universe
  parameters `0` (so `R` ranges over commutative rings in `Type`);
- `U` a compact open subgroup of `G(𝔸_f)` (`CompactOpenLevel`);
- `K` a field of characteristic zero and `k` an algebraically closed field with an algebra
  map `K → k`;
- `π_f` a representation of `G(𝔸_f)` on a `K`-vector space `V` (in `Type`) that is admissible
  (`Langlands.IsAdmissible`) and whose extension of scalars to `k` (the composite of `π_f`
  with `Module.End.baseChangeHom K k V`) is irreducible (`Representation.IsIrreducible`).

Then there is a finite set `S₂` of natural numbers such that for every prime `p₀ ∉ S₂`:

- `F` is unramified at the place `rationalPrimePlace p₀` of `ℚ` (`IsUnramifiedAt`);
- there are a standard unramified chart `ch` at this place and a subgroup `K^{p₀}` of
  `G(𝔸_f^{p₀})` (`PrimeToPoints p₀`) such that `finiteAdelicPointsSplit` maps `U` onto the
  product of the preimage of `ch.level` under `dividingLocalMap` and `K^{p₀}`, that is,
  `U = ch.level × K^{p₀}`;
- there are a smooth representation `π_{p₀}` of `G(ℚ_{p₀})` (`SmoothRep K (LocalPoints …)`)
  and a representation `π^{p₀}` of `G(𝔸_f^{p₀})` (`Rep K (PrimeToPoints p₀)`) over `K` with an
  equivalence of `π_f` with `Representation.tprod` of `π_{p₀} ∘ finiteLocalMap` and
  `π^{p₀} ∘ snd ∘ finiteAdelicPointsSplit`.

This conclusion has the form of the body of `HarrisMiddleDegreeGoodPrimesStatement` (module
`Langlands.Shimura.PEL.RightFrame.HarrisMiddleDegreeGaloisStatement`) for the level `U`, with
`k` the algebraic closure of `K`.

## Sources

Kottwitz, *On the λ-adic representations associated to some simple Shimura varieties*
(Invent. Math. 108, 1992), registered `kottwitz-1992-lambda-adic-simple-shimura`, Section 1,
printed pp. 655–656, fixes a finite set of bad primes outside which the group is unramified
and the level is a product `K_p K^p` with `K_p` hyperspecial; this is the input recorded by
`KottwitzGoodPrimesCofiniteStatement`. The factorization at one prime is the local step of
D. Flath, *Decomposition of representations into tensor products* (1979), registered
`flath-1979-tensor-products`, Theorem 2 (printed p. 181), there over `ℂ`; the version over the
field of definition `K` and its proof are described in `HeckeCommutativeFactorization.md`.

## The Lean proof

**The place above `p₀`.** These results hold for any `τ : AlgebraInvolution ℚ A` with `A`
finite over `ℚ`, and a prime `p₀`.

- `uniqueDividingPlace p₀`: `rationalPrimePlace p₀` is the only finite place of `ℚ` whose prime
  ideal contains `p₀` (`eq_rationalPrimePlace`).
- `dividingCompletionEquiv p₀`: evaluation at that place is an isomorphism of topological
  `ℚ`-algebras `Π_{v ∣ p₀} ℚ_v ≃ ℚ_{p₀}` (`Homeomorph.piUnique`). Through the Library's
  `pointsContinuousEquiv` it gives `dividingLocalEquiv p₀ τ`, an isomorphism of topological
  groups `τ.DividingPoints p₀ ≃ G(ℚ_{p₀})`, which is `dividingLocalMap` at the place
  (`dividingLocalEquiv_apply`).
- `localSplit p₀ τ : G(𝔸_f) ≃ G(ℚ_{p₀}) × G(𝔸_f^{p₀})` composes `finiteAdelicPointsSplit` with
  `dividingLocalEquiv` on the first factor (`localSplit_apply`). Its first component is
  `finiteLocalMap (rationalPrimePlace p₀)` (`localSplit_apply_fst`, from the Library's
  `dividingLocalMap_finiteAdelicPointsSplit`).

**Split levels.** Let `J` be a subgroup of `G(𝔸_f)` that `finiteAdelicPointsSplit` maps onto
the product of the preimage of `L_p ⊆ G(ℚ_{p₀})` under `dividingLocalMap` and a subgroup
`K^{p₀}` (the splitting condition of `IsKottwitzGoodPrime`).

- `exists_mem_localSplit_eq`: every `x ∈ L_p` is `localSplit j = (x, 1)` for some `j ∈ J`.
- `coe_eq_image_localSplit_fst`: `L_p` is the image of `J` under the first component of
  `localSplit`.
- `splitLevel`: if `J` is compact open, so is `L_p`, being the image of `J` under the
  continuous open map `fst ∘ localSplit`; `splitLevel_subgroup` says its subgroup is `L_p`.

**Factorization at a split prime.** `exists_equiv_tprod_of_split`: let `J = L_p × K^{p₀}` be
compact open and fix a nonzero vector `v` of `π_f`, where `π_f` is admissible over `K` and
irreducible over an algebraically closed field `k` of characteristic zero, and let the Hecke
algebra `LevelHecke.LevelHeckeAlgebra k L_p` be commutative. Then `π_f ≅ π_{p₀} ⊗ π^{p₀}` as
in the main theorem. The proof transports `π_f` along `localSplit.symm` to a representation
`ρ` of `G(ℚ_{p₀}) × G(𝔸_f^{p₀})`. It is admissible by the Library's
`isAdmissible_comp_continuousMulEquiv` and irreducible over `k` because
`ρ(localSplit g) = π_f(g)` (with `HeckeFactorization.eq_top_of_isIrreducible`). The vector `v`
is fixed by `L_p × 1` by `exists_mem_localSplit_eq`. Then
`HeckeFactorization.exists_equiv_tprod_of_forall` with the level `splitLevel` gives
`ρ ≅ π₁ ⊠ π₂`, and composing with `localSplit`, with `localSplit_apply_fst`, gives the
equivalence for `π_f`.

**Assembly.**

- `exists_ne_zero_of_isIrreducible_baseChange`: `V` is nonzero, since an irreducible
  representation is nonzero (the Library's `Langlands.CommutingFamily.exists_ne_zero_of_irreducible`)
  and `k ⊗_K 0 = 0`.
- `exists_level_fixing`: a vector of a smooth representation is fixed by a compact open
  subgroup, the intersection of a given compact open `U` with an open subgroup fixing it (a
  closed subset of the compact `U`).
- `chartLevel_hecke_comm`: the commutativity hypothesis at the place `rationalPrimePlace p₀`.

`exists_goodPrimes_factorization` chooses `v ≠ 0` in `V` and a compact open `J` fixing it, and
applies the good-primes hypothesis to `U` and to `J`, with finite sets `S_U` and `S_J`; it takes
`S₂ = S_U ∪ S_J`. For a prime `p₀ ∉ S₂`, the good-prime condition for `U` gives
unramifiedness, a chart `ch` and the splitting of `U` (the place in `IsKottwitzGoodPrime` is
`rationalPrimePlace p₀` by uniqueness). The good-prime condition for `J` gives a chart `c'` with
`J = c'.level × K'^{p₀}`, and `exists_equiv_tprod_of_split` with `L_p = c'.level`, whose Hecke
algebra over `k` is commutative by `chartLevel_hecke_comm`, gives the factorization. The
characteristic of `k` is zero because `K → k` is injective.
