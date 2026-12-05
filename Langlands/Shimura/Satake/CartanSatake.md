# Cartan triangularity and injectivity of the Satake transform

`Langlands.Shimura.Satake.CartanSatake` derives injectivity over a field of characteristic
zero from the Cartan decomposition and the triangularity of the unnormalized transform
`S` from `Langlands.Shimura.Satake.IwasawaSatake`.

## Source

Cartier, *Representations of p-adic groups: a survey*, Corvallis I (1979), §4.2, proof of
Theorem 4.1 (printed pp. 147–149), source `cartier-1979-representations-padic-groups`.
The injectivity argument uses the triangularity and nonzero leading coefficients of the
characteristic functions of double cosets. Here the coefficients of the unnormalized
transform are finite coset counts.

## Declarations

- `doubleCosets K t : Set (G ⧸ K)`: the left cosets `k t K` with `k ∈ K`, so the left cosets
  contained in `K t K`. Lemmas: `self_mem_doubleCosets`, `smul_mem_doubleCosets`,
  `smul_mem_doubleCosets_iff`.
- `heckeFun_smul`: the function on `G ⧸ K` underlying an element of the Hecke algebra is
  invariant under left translation by `K`. `heckeFun_eq_of_mem_doubleCosets`: such a function is
  constant on `doubleCosets K t`.
- `doubleCosetElement Ω K t hfin`: the characteristic function of `K t K`, as an element of
  `LevelHeckeAlgebra Ω K`, given that `doubleCosets K t` is finite. `heckeFun_doubleCosetElement`
  gives its values.
- `IwasawaValuation.satake_doubleCosetElement_coeff`: the coefficient of
  `S(1_{K t K})` at `l` is the number of left cosets in `K t K` of valuation `l`. Two
  consequences follow: `exists_of_satake_doubleCosetElement_coeff_ne_zero` (a nonzero
  coefficient at `l` comes from a coset of valuation `l`) and
  `satake_doubleCosetElement_coeff_self_ne_zero` (in characteristic zero the coefficient at
  `ν t` is nonzero, since `t K` is such a coset).
- `CartanDatum ν`: the data of a Cartan decomposition adapted to the Iwasawa valuation `ν`:
  - a set `D ⊆ Λ` of dominant elements;
  - a relation `le` (written `≼`) that is reflexive, transitive and antisymmetric, with
    `{l ∈ D | l ≼ μ}` finite for every `μ`;
  - representatives `t μ ∈ G` with `ν (t μ) = μ` for `μ ∈ D`;
  - the double cosets `K t_μ K`, `μ ∈ D`, cover `G` (field `cover`, on left cosets);
  - every left coset in `K t_μ K` has valuation `≼ μ` (field `le_of_mem`);
  - each `K t_μ K` is a finite union of left cosets (field `finite_cosets`).
- `CartanDatum.satake_injective`: over a field of characteristic zero, `S` is injective. Proof:
  for `a ≠ 0`, each left coset in the support of `a` lies in some `K t_μ K`, with `μ ∈ D`.
  Choose such a `μ` that is maximal for `≼`, using the cardinality of `{l ∈ D | l ≼ μ}`. The cosets of valuation `μ` in the
  support of `a` are exactly those of valuation `μ` in `K t_μ K`. So the coefficient of `S a`
  at `μ` is `a(t_μ K)` times their number, and this number is positive.
