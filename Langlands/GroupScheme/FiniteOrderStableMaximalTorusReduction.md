# Reduction of the stable maximal torus to a stable Borel subgroup

The module `Langlands.GroupScheme.FiniteOrderStableMaximalTorusReduction` proves

```
finiteOrderStableMaximalTorus_of_automorphismStableBorel :
  AutomorphismStableBorelStatement.{u} → FiniteOrderStableMaximalTorusStatement.{u}
```

So the maximal-torus part of R. Steinberg, *Endomorphisms of linear algebraic groups*,
Mem. Amer. Math. Soc. 80 (1968), Theorem 7.5, for automorphisms of finite order in
characteristic zero (`FiniteOrderStableMaximalTorusStatement`), follows from Steinberg's
Theorem 7.2 for automorphisms: every automorphism of a smooth connected affine group over an
algebraically closed field maps some Borel subgroup into itself
(`AutomorphismStableBorelStatement`). The argument is Steinberg's deduction of 7.5 from 7.2
and 7.6, in the solvable case 7.6 being the statement
`SolvableFiniteOrderStableMaximalTorusStatement`, whose proof
`solvableFiniteOrderStableMaximalTorus` the module imports.

## Restricting a finite-order automorphism to a closed subgroup

`FiniteOrderStableMaximalTorus.exists_aut_of_comp_eq`: let `b : B ⟶ H` be a closed subgroup,
`α` an automorphism of `H` with `α ^ m = 1` and `m > 0`, and `c : B ⟶ B` a homomorphism with
`c ≫ b = b ≫ α`. Then `c` is the underlying morphism of an automorphism `cB` of `B` with
`cB ^ m = 1`.

Proof. Write `cⁿ` for the `n`-fold composite of `c` (computed in the monoid `End B`). By
induction, `cⁿ ≫ b = b ≫ αⁿ`; for `n = m` this gives `cᵐ ≫ b = b`, and since a closed
immersion is a monomorphism, `cᵐ = 𝟙` (the cancellation lemma `cancel_of_mono` of
`SolvableFiniteOrderStableMaximalTorusProof`). Writing `m = k + 1`, the composite `cᵏ` is then
a two-sided inverse of `c`, so `c` is the morphism of an isomorphism `cB`. A second induction
shows that the morphism of `cB ^ n` is `cⁿ`, so `cB ^ m = 1`.

## The reduction

Given `H` smooth, affine and connected over an algebraically closed field `K` of characteristic
zero and `α` with `α ^ m = 1`, `m > 0`:

1. `AutomorphismStableBorelStatement` gives a Borel subgroup `b : B ⟶ H` and `c : B ⟶ B` with
   `c ≫ b = b ≫ α`. The Borel subgroup `B` is smooth, connected, solvable, and affine because
   `b` is a closed immersion.
2. By the lemma above, `c` underlies an automorphism `cB` of `B` with `cB ^ m = 1`.
3. `solvableFiniteOrderStableMaximalTorus` applied to `B` and `cB` gives a maximal torus
   `j : T ⟶ B` and `β : T ⟶ T` with `β ≫ j = j ≫ c`.
4. The composite `j ≫ b` is a maximal torus of `H`: `borelMaximalTorus` gives a maximal torus
   `f ≫ b` of `H` that factors through `B`, maximal tori of the solvable group `B` are conjugate
   (`solvableMaximalTorusConjugacy`), and `MaximalToriAreConjugate.isMaximalTorus_comp`
   transfers ambient maximality from `f` to `j`.
5. Finally `β ≫ j ≫ b = j ≫ c ≫ b = j ≫ b ≫ α`.
