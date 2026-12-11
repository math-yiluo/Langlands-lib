# The algebraic subquotient theorem for a minimal parabolic

`Langlands.RealReductive.AlgebraicSubquotientTheoremStatement` is item S5.3c of the design
note `notes/representation/real-reductive-groups-design.md`. It states Harish-Chandra's
subquotient theorem, in Lepowsky's algebraic form, for a linear real reductive group of inner
type and a fixed minimal parabolic pair.

## Statement

Let `R` be a real reductive group of inner type (`R.IsInnerType`), `P` a minimal parabolic pair
(`P.IsMinimal`) and `X` an irreducible algebraic `(𝔤_ℂ, K)`-module (`GKModule`, with
`X.IsIrreducible`). Then there are

- inducing data `d : MinimalPrincipalSeriesData P`: an irreducible finite-dimensional unitary
  Hilbert representation `σ` of the zero Levi subgroup `M` and an exponent `ν ∈ 𝔞_ℂ^*`;
- a structure `Y : d.HarishChandraModule` of `(𝔤_ℂ, K)`-module on the smooth `K`-finite vectors
  of the normalized principal series `normalizedInduction P σ ν`, given by the compact and
  differentiated actions (`IsHarishChandraModuleOf`);
- a `(𝔤_ℂ, K)`-module `W` with a linear injection `i : W → Y` and a linear surjection
  `q : W → X`, both intertwining the actions of `K` and of `𝔤_ℂ` (`GKModule.IsIntertwiner`).

So `X` is isomorphic to `i(W) / i(ker q)`, a subquotient of the Harish-Chandra module of the
principal series. Both `MinimalPrincipalSeriesData` and its `HarishChandraModule` are those of
the module `AlgebraicMinimalPrincipalSeriesSubrepresentationStatement`. The universe of `σ`'s
space is independent of that of `X`; `W` lives in the universe of the principal series space.

## Comparison with the source

Wallach 1988, Theorem 3.5.6 (statement printed p. 88, proof pp. 88–91), proves that an
irreducible `(𝔤, K)`-module is a subquotient of some `X^σ` induced from a minimal parabolic,
following Lepowsky. There `G` is connected; the connectedness of `K` enters in 3.5.2, printed
p. 87, through `V(γ) = {v : I_γ v = 0}`. Wallach 3.9.4, printed p. 100, extends the theorem to
groups of inner type. The Hecke algebra `H(𝔤, K) = U(𝔤) ⊗_{U(𝔨)} H(K)` of 3.9.7, printed
pp. 101–102, and the inner-type forms 3.9.8–3.9.9, printed p. 103, of 3.5.3–3.5.4 carry
Lepowsky's argument over. The statement here keeps the inner-type hypothesis of that extension.

An irreducible algebraic `(𝔤, K)`-module is admissible (Wallach 1988, 3.4.7–3.4.8, printed
pp. 84–85), so no admissibility hypothesis is written. Minimal parabolic pairs are conjugate
under `K`, so the theorem holds for each fixed minimal pair, as stated. Wallach induces from
irreducible representations of `M`, which is compact, so they are finite-dimensional and
unitary for a suitable inner product, as `MinimalPrincipalSeriesData` requires. A different
normalization of the induction by `ρ` only shifts the exponent, which is existentially
quantified. Wallach's induced module consists of the `K`-finite vectors; the module `Y` consists
of the smooth `K`-finite vectors, which is the same space, since the induced representation is
admissible and its `K`-finite vectors are smooth.

The statement is used for the subquotient theorem of Hilbert representations (S5.3) and, with
`SubquotientGlobalizationStatement`, to realize an irreducible `(𝔤, K)`-module as the
Harish-Chandra module of a Hilbert representation in the proof of Casselman's non-vanishing
theorem (S5.3a).
