# Proof: a stable torus through a fixed semisimple point

The module `Langlands.GroupScheme.FiniteOrderStableTorusProof` proves

```lean
theorem Langlands.GroupScheme.finiteOrderStableTorus : FiniteOrderStableTorusStatement.{u}
```

`FiniteOrderStableTorusStatement` (in
[`FiniteOrderStableTorusStatement`](FiniteOrderStableTorusStatement.md)) says: let `G` be a
connected reductive group over an algebraically closed field `K` of characteristic zero, `α`
an automorphism of `G` with `α ^ m = 1` for some `m > 0`, and `s` a `K`-point of `G` fixed by
`α` that lies in the image of a homomorphism from a torus. Then there are a torus `A`, a closed
subgroup `i : A ⟶ G` and an endomorphism `β` of `A` with `β ≫ i = i ≫ α`, such that `s` lies in
the image of `i`. The module proves no other statement of the Library and adds no axioms.

## Source

The result is derived from R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem.
Amer. Math. Soc. 80 (1968), Theorem 7.5 (an automorphism of finite order of a connected group
maps some Borel subgroup and some maximal torus of it into themselves), applied to the
restriction of `α` to the identity component of the centralizer of `s`.

## Proof

The theorem applies
`FiniteOrderStableTorusReduction.finiteOrderStableTorus_of_stableMaximalTorus`, from
[`FiniteOrderStableTorusReduction`](FiniteOrderStableTorusReduction.md), to
`finiteOrderStableMaximalTorus`, from
[`FiniteOrderStableMaximalTorusProof`](FiniteOrderStableMaximalTorusProof.md).

1. `finiteOrderStableMaximalTorus` proves `FiniteOrderStableMaximalTorusStatement`: an
   automorphism of finite order of a smooth, affine, connected group scheme over an
   algebraically closed field of characteristic zero maps some maximal torus into itself
   (Steinberg's Theorem 7.5, maximal-torus part).
2. `finiteOrderStableTorus_of_stableMaximalTorus` derives `FiniteOrderStableTorusStatement`
   from it. It takes the identity component `H` of the centralizer of `s`, a smooth, affine,
   connected closed subgroup of `G` that `α` maps onto itself because `α` fixes `s`. The
   restriction of `α` to `H` has finite order, so it maps a maximal torus `A` of `H` into
   itself. The torus whose image contains `s` maps into `H`, so `s` lies in some maximal torus
   of `H`; since `s` is central in `H` and all maximal tori of `H` are conjugate, `s` lies in
   `A`. Finally `A`, a closed subgroup of `H`, is a closed subgroup of `G`.
