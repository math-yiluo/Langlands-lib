# Left exactness and rank bounds for prime-adic Tate modules

The module `Langlands.AbelianScheme.Tate.PrimeAdicExactness` (namespace
`Langlands.GroupScheme.Tate.PrimeAdic`) proves general facts about the integral prime-adic
Tate module `Integral G T p` of a commutative group object `G` in `Over S`, evaluated at a
test object `T`, and its rational version `Rational G T p = ℚ_[p] ⊗[ℤ_[p]] Integral G T p`
(both defined in `Langlands.AbelianScheme.Tate.PrimeAdic`). They bound the dimension of a
rational Tate module from an exact sequence or an injection of integral Tate modules. They do
not use right exactness of Tate modules or the divisibility of point groups.

## Linear algebra over a flat field extension

Let `R → K` be a ring map to a field such that `K` is flat over `R`.

- `finiteDimensional_baseChange_of_exact`: if `L → M → N` is exact at `M` and `K ⊗ L` and
  `K ⊗ N` are finite dimensional, then `K ⊗ M` is finite dimensional and
  `dim (K ⊗ M) ≤ dim (K ⊗ L) + dim (K ⊗ N)`. Flatness keeps the sequence exact after base
  change (`Module.Flat.lTensor_exact`). The kernel of `K ⊗ M → K ⊗ N` is then the image of
  `K ⊗ L`. Rank–nullity bounds `dim (K ⊗ M)` by the dimension of that image plus the
  dimension of the image in `K ⊗ N`.
- `finiteDimensional_baseChange_of_injective`: an injection `M → N` stays injective after
  base change. So `K ⊗ M` is finite dimensional of dimension at most `dim (K ⊗ N)` whenever
  `K ⊗ N` is finite dimensional.

`padic_flat` records that `ℚ_[p]` is flat over `ℤ_[p]`, being a localization (its field of
fractions). `finrank_baseChange_pi` computes `dim_{ℚ_[p]} (ℚ_[p] ⊗ (I → ℤ_[p])) = |I|`
for a finite type `I`.

## Tate modules

- `map_kernelι_exact`: for a homomorphism `f : G ⟶ H` of commutative group objects, the
  sequence `Integral (kernel f) T p → Integral G T p → Integral H T p` is exact at the middle
  term. This is the left exactness of the Tate module. A compatible system `(y_n)` of
  `p^n`-torsion points of `G` killed by `f` lifts levelwise through `kernelPointsEquiv` to
  points `t_n` of the scheme-theoretic kernel. Since `kernelι f` is a monomorphism, the `t_n`
  are again `p^n`-torsion and compatible under the transition maps (multiplication by `p`).
  The converse inclusion is `kernelι f ≫ f = 1` levelwise.
- `map_pi_injective`: let `f_i : G ⟶ H_i` be a family of homomorphisms. Suppose every point
  `s : T ⟶ G.X` with `s ^ (p ^ n) = 1` and `s ≫ f_i = 1` for all `i` is trivial. Then the
  induced map `Integral G T p → ∏ i, Integral (H_i) T p` is injective: an element of its
  kernel has each level `x_n` killed by all `f_i`, hence trivial.
- `nonempty_gm_integralEquiv`: over a separably closed field `k` with `(p : k) ≠ 0`, the
  integral Tate module of `𝔾_m` at the base point `Over.mk (𝟙 (Spec k))` is free of rank one
  over `ℤ_[p]`. The proof composes `Gm.TateComparison.primeIntegralEquiv` (the Tate module of
  `𝔾_m` at an affine point is the Tate module of the unit group of the ring of global sections),
  `TateTwist.mapEquiv` along the isomorphism `Γ(Spec k, ⊤) ≃+* k`, and
  `TateTwist.integralRankOne` (the module `Langlands.AbelianScheme.Tate.TwistRankProof`).

## Provenance

These are standard properties of Tate modules defined as inverse limits of torsion
subgroups. They make the rank count of SGA 7 I, Exposé IX, (2.1.8)–(2.1.11), work using only
left exactness: the rank of the middle term of `0 → T_ℓ(K) → T_ℓ(G) → T_ℓ(B)` is bounded by
the ranks of the outer terms. The statements and proofs here are derived from the definitions
in `Langlands.AbelianScheme.Tate.PrimeAdic` and do not follow a particular printed source.
