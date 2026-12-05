# Iwasawa decomposition and the Satake isomorphism on a unitary similitude chart

The declarations are in `Langlands.Shimura.KottwitzLocal`. The module concerns the
hyperspecial levels of a geometric chart `C : GeometricChart c θ` (module
`KottwitzLocalTestDatum`) of an unramified chart `c` at a prime `p`. Here `σ` is a
second-kind involution (`SecondKindInvolution E K A`) of a `K`-algebra `A` that is
finite-dimensional over `ℚ`, `K` is a CM field with totally real subfield `E`, and `Φ` is a
CM section with `hΦ : IsCMSection E K Φ`. The module defines the relative Weyl group and the
image of the Satake transform in absolute coordinates. It states two propositions,
`IwasawaExponentsExistenceStatement` and `SatakeIsomorphismStatement`, and proves nothing.
They supply the fields `baseIwasawa` and `extensionIwasawa` of a `SphericalBaseChange`
(module `KottwitzSphericalBaseChange`) and the properties of `satakeTransform` from which
its algebra map `hom` is built.

## Coordinates

A cocharacter of the diagonal torus over `ℚ̄_p` is an element
`a : Cocharacter E n = ℤ × ((E →+* ℝ) → Fin n → ℤ)`. Its first component is the multiplier
exponent, and `a.2 τ` gives the exponents of the diagonal matrix at the embedding `Φ τ`.
The Galois action is `cocharPullback n G` for a conjugation-compatible permutation `G` of the
real embeddings (`CMPerm`). The Frobenius permutation selected by `θ` is
`frobeniusCMPerm hΦ θ`, and an unramified extension of degree `r` corresponds to its power
`(frobeniusCMPerm hΦ θ) ^ r`.

* `weylAct w a`: the action of an element `w : (E →+* ℝ) → Equiv.Perm (Fin n)` of the
  absolute Weyl group `∏_τ S_n` of the diagonal torus. The coordinate `k` of the factor `τ`
  moves to `w τ k`, and the multiplier coordinate is fixed.
* `IsGaloisFixedWeylElement G w`: `w` commutes with `cocharPullback n G` on all cocharacters.
  For `G` a power of the Frobenius permutation these are the Galois-fixed elements of the
  absolute Weyl group. For the quasi-split group at hand they form the relative Weyl group of
  the maximal split torus (Borel, *Automorphic L-functions*, Corvallis Part II (1979), §6.1,
  printed p. 35).
* `rationalSatakeImage G p r`: the functions `ψ : Cocharacter E n →₀ ℂ` such that
  1. every cocharacter in the support of `ψ` is fixed by `cocharPullback n (G ^ r)`;
  2. `ψ (weylAct w a) = ψ a` for every `w` with `IsGaloisFixedWeylElement (G ^ r) w`;
  3. for every `a` there is a rational `q` with `ψ a = q · (√p)^(-r · twoRhoPairing a)`.

## `IsSatakeIsomorphism`

`IsSatakeIsomorphism hΦ C e r I`, for a field `S` with an embedding `e : S → ℚ̄_p`, a
subgroup `J` of the points over `S` and Iwasawa exponents `I : IwasawaExponents hΦ C e J`,
says that `satakeTransform hΦ C e r I` from `LevelHeckeAlgebra ℚ J` to `Cocharacter E n →₀ ℂ`
has the following properties:

* it sends `1` to `Finsupp.single 0 1`;
* it is multiplicative for the group-algebra product, that is, after
  `AddMonoidAlgebra.ofCoeff`;
* it is injective;
* its range is `rationalSatakeImage (frobeniusCMPerm hΦ θ) p r`.

The transform `satakeTransform` sends `f` to
`∑_{gJ} f(gJ) · (√p)^(-r⟨2ρ, a(gJ)⟩) · [a(gJ)]`, where `a(gJ)` is the Iwasawa exponent of the
coset `gJ`. Its additivity is immediate from this definition.

## `IwasawaExponentsExistenceStatement`

`IwasawaExponentsExistenceStatement.{u, v, w, uU} σ n hΦ`: let `0 < n`. For every prime `p`
with `K` unramified at `p`, every unramified chart `c`, every `θ` and every geometric chart
`C`, there are Iwasawa exponents (`IwasawaExponents`) for two levels:

* the chart level `c.level` over `BaseField p = ℚ_p`, with `baseEmbedding p`;
* the integral level `integralLevel C (X.embedding.restrictScalars ℚ)` over the field `F` of
  every `X : FrobeniusExtension p r`.

Iwasawa exponents assign to every left coset `gJ` the unique cocharacter `a` such that
`gJ = t u J`, where `t` is a point whose multiplier is `p^{a.1}` and whose matrices are the
diagonal matrices `p^a` (`IsCocharacterPoint`) and `u` is a point of the upper unipotent
radical (`IsUpperUnipotent`).

### Origin

The level is a hyperspecial maximal compact subgroup in good position with respect to the
upper triangular Borel subgroup `B = T U` of the chart. The Iwasawa decomposition
`G(F) = B(F) J` (Cartier, *Representations of p-adic groups: a survey*, Corvallis Part I
(1979), §3.5, printed p. 140, for a special good maximal compact subgroup) writes every coset
as `t u J` with `t ∈ T(F)` and `u ∈ U(F)`. Since `T` is unramified,
`T(F) / T(𝒪_F)` is the group of cocharacters fixed by the Frobenius of `F`, so `t` can be
taken to be the point `p^a`. The exponent is unique because
`T(F) U(F) ∩ J = T(𝒪_F) U(𝒪_F)`. The group is quasi-split, and its maximal torus is the
centralizer of a maximal split torus (Borel, Corvallis Part II (1979), §6.1, printed p. 35).

## `SatakeIsomorphismStatement`

`SatakeIsomorphismStatement.{u, v, w, uU} σ n hΦ`: let `0 < n`. For every prime `p` with `K`
unramified at `p`, every unramified chart `c`, every `θ` and every geometric chart `C`:

* `IsSatakeIsomorphism hΦ C (baseEmbedding p) 1 I` for all Iwasawa exponents `I` of the chart
  level over `ℚ_p` (residue degree `1`);
* `IsSatakeIsomorphism hΦ C (X.embedding.restrictScalars ℚ) r I` for every
  `X : FrobeniusExtension p r` and all Iwasawa exponents `I` of its integral level (residue
  degree `r`).

### Origin

For a special good maximal compact subgroup `J`, Cartier, Corvallis Part I (1979), §4.2,
formula (19), printed p. 146, defines the Satake transform
`Sf(t) = δ(t)^{1/2} ∫_U f(tu) du`. Theorem 4.1, printed p. 147, with its proof on printed
pp. 147–148, states that it is an isomorphism of the spherical Hecke algebra onto the
`W`-invariant functions on `T(F) / T(𝒪_F)`, where `W` is the relative Weyl group. Borel,
Corvallis Part II (1979), §7.1, printed pp. 38–39, states the same isomorphism in the
unramified setting. The Library's `satakeTransform` is this transform with `vol(U ∩ J) = 1`:

* the cosets with exponent `a` are the cosets `p^a u J` with `u ∈ U(F) / (U(F) ∩ J)`, so the
  sum over them is the integral over `U`;
* `δ(p^a)^{1/2} = (√p)^{-r⟨2ρ, a⟩}`, because `δ(p^a) = |p|_F^{⟨2ρ, a⟩}` and `|p|_F = p^{-r}`
  for `F` unramified of degree `r`.

The three conditions of `rationalSatakeImage` describe the image of the rational Hecke
algebra:

1. The support condition describes `T(F) / T(𝒪_F)` as the cocharacters fixed by the
   Frobenius of `F`.
2. The invariance condition is invariance under the relative Weyl group, which is the group
   of Galois-fixed elements of the absolute Weyl group (Borel §6.1).
3. The rationality condition records that each coefficient is a rational number times
   `δ^{1/2}`.

The rationality condition does not shrink the image. Take the characteristic function of
`J p^λ J` for `λ` dominant. Its transform has as coefficient at `λ` a positive integer (the
number of cosets `p^λ u J` in `J p^λ J`) times `δ^{1/2}(λ)`. Its support lies in the Weyl
orbits of the dominant cocharacters `μ ≤ λ` (Cartier, proof of Theorem 4.1). Subtract a
rational multiple of this transform to remove the largest dominant `λ` in the support. By
induction on the dominant support, every `W`-invariant function whose coefficients are
rational multiples of `δ^{1/2}` is the transform of a rational Hecke element.

For `n = 0` the levels are not compact (see `ChartLevelTopologyStatement`), which is why the
hypothesis `0 < n` is there. The hypothesis that `K` is unramified at `p` makes the group
unramified and the levels hyperspecial.
