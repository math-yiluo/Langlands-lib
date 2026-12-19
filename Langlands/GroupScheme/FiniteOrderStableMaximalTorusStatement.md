# Statement: a maximal torus stable under a finite-order automorphism

`Langlands.GroupScheme.FiniteOrderStableMaximalTorusStatement.{u} : Prop` is a
statement-only, `Prop`-valued definition. This module does not prove it, and it adds no
other definitions, theorems or axioms. It imports
[`Torus.Maximal`](Torus/Maximal.md), which provides the predicate `IsMaximalTorus`, and
through its imports the structure `CommGroupScheme`, its homomorphisms with
`CommGroupScheme.groupHom`, and the predicates `IsTorus` and `IsClosedSubgroup`.

`GroupScheme S` is `Grp (Over S)`. For a commutative group scheme `T` and a homomorphism
`j : T.toGrp ⟶ H`, `IsMaximalTorus j` says that `T` is a torus (`IsTorus T.toGrp`), that `j`
is a closed immersion (`IsClosedSubgroup j`), and that `j` factors through no strictly larger
closed torus of `H`: whenever `j = f ≫ j'` with `j' : T'.toGrp ⟶ H` a closed subgroup and
`T'` a torus, `f` is an isomorphism. A homomorphism `β : T ⟶ T` of commutative group schemes
is an element of `Additive (T.toGrp ⟶ T.toGrp)`, and `CommGroupScheme.groupHom β` is the
underlying homomorphism of group schemes.

## Statement and quantifiers

The proposition quantifies over:

- an algebraically closed field `K : Type u` of characteristic zero;
- a group scheme `H` over `Spec K` with instance arguments `Smooth H.X.hom`,
  `IsAffineHom H.X.hom` and `ConnectedSpace H.X.left`: `H` is smooth, affine and connected
  over `K`, that is, a connected linear algebraic group;
- an automorphism `α : Aut H` and a natural number `m` with `0 < m` and `α ^ m = 1`.

`H` is not assumed to be reductive.

## Conclusion

There are a commutative group scheme `T` over `Spec K`, a homomorphism `j : T.toGrp ⟶ H`
and a homomorphism `β : T ⟶ T` such that:

- `IsMaximalTorus j`: `j` is a maximal torus of `H`;
- `CommGroupScheme.groupHom β ≫ j = j ≫ α.asIso.hom`: `α` maps the maximal torus into
  itself, and `β` is its restriction.

The hypothesis `0 < m` is needed: with `m = 0` the condition `α ^ m = 1` is empty and the
statement would say that every automorphism maps some maximal torus into itself. This fails
for `H = SL₂`, `α = Int(u)` with `u` a non-trivial unipotent element: if `Int(u)` maps a
maximal torus `T` into itself then `u` normalizes `T`; the normalizer contains `T` with index
2, so `u²` is a unipotent element of the torus `T`, hence `u² = 1` and `u = 1` in
characteristic zero.

## Mathematical origin

The statement is the maximal-torus part of R. Steinberg, *Endomorphisms of linear algebraic
groups*, Mem. Amer. Math. Soc. 80 (1968), Theorem 7.5 (printed p. 51):

> Every semisimple automorphism `σ` of an algebraic group `G` fixes a Borel subgroup and a
> maximal torus thereof.

Steinberg works with linear algebraic groups over an algebraically closed field, and on the
same page calls an automorphism of `G` semisimple if it is induced by conjugation by a
semisimple element of some algebraic group containing `G`. An automorphism `α` of `H` with
`α ^ m = 1` and `m > 0` is induced by conjugation by the generator of the finite cyclic
factor of the semidirect product `H ⋊ ℤ/mℤ`, in which `ℤ/mℤ` acts through `α`. That
generator has finite order. In characteristic zero an element of finite order of a linear
algebraic group is semisimple, because the unipotent part of its Jordan decomposition has
finite order and the only unipotent element of finite order is `1`. So `α` is semisimple in
Steinberg's sense, and Theorem 7.5 gives a maximal torus `T` with `α(T) = T`; the inclusion
`j` of `T` and the restriction `β` of `α` to `T` satisfy the conclusion.

## Scope

All objects are in universe `u`. The proposition does not state:

- that `α` fixes a Borel subgroup containing the maximal torus, which is the other half of
  Steinberg's Theorem 7.5;
- that `β` is an automorphism of `T`, although it is one because `α` has finite order;
- anything for semisimple automorphisms of infinite order, over fields that are not
  algebraically closed, or in positive characteristic.
