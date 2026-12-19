# Proof: a finite-order automorphism stabilizes a maximal torus

The module `Langlands.GroupScheme.FiniteOrderStableMaximalTorusProof` proves

```
finiteOrderStableMaximalTorus : FiniteOrderStableMaximalTorusStatement.{u}
```

Let `H` be a smooth, affine, connected group scheme over an algebraically closed field `K` of
characteristic zero, and `α` an automorphism of `H` with `α ^ m = 1` for some `m > 0`. Then `H`
has a maximal torus `j : T ⟶ H` and an endomorphism `β` of `T` with `β ≫ j = j ≫ α`. This is
the maximal-torus part of R. Steinberg, *Endomorphisms of linear algebraic groups*, Mem. Amer.
Math. Soc. 80 (1968), Theorem 7.5, for automorphisms of finite order in characteristic zero.

## Proof

The proof applies `finiteOrderStableMaximalTorus_of_automorphismStableBorel`, from
`FiniteOrderStableMaximalTorusReduction`, to `automorphismStableBorel`, from
`Absolute.AutomorphismStableBorelProof`. As in Steinberg's deduction of 7.5 from 7.2 and 7.6:

1. `automorphismStableBorel` (Steinberg 7.2) gives a Borel subgroup `B` of `H` that `α` maps into
   itself.
2. The restriction of `α` to `B` is an automorphism of finite order dividing `m`.
3. `solvableFiniteOrderStableMaximalTorus` (Steinberg 7.6 for finite-order automorphisms in
   characteristic zero) gives a maximal torus of the solvable group `B` that the restriction
   maps into itself.
4. A maximal torus of a Borel subgroup is a maximal torus of `H`.
