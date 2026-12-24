# Braid relations for the dual simple Tits elements of a pinned dual group

The module `Langlands.Endoscopy.Cover.PinnedDualGroupBraid` proves

```
PinnedDualGroup.braid : PinnedDualGroup.BraidStatement.{u, v, w}
```

through the reduction

```
PinnedDualGroup.braid_of_simpleTitsUnique
    (hU : PinnedDualGroup.SimpleTitsUniqueStatement.{u, v, w}) :
    PinnedDualGroup.BraidStatement.{u, v, w}
```

Both statements are in `Langlands.Endoscopy.Cover.PinnedDualGroup`. `BraidStatement` says that
for every pinned dual group `D : PinnedDualGroup P b L` and every family
`m : b.support → ComplexGL L.n` of dual simple Tits elements (`m a` satisfies
`TransferFactor.IsDualSimpleTitsElement L.group P D.torusEmbedding D.rootEmbedding a (m a)`),
and all simple indices `a, c`, the products of `m` along the two alternating words of length
`d = orderOf (s_a s_c)` agree, where `s_a = RootPairing.weylGroup.ofIdx P a` is the simple
reflection in the Weyl group of the pairing `P`:

```
((CoxeterSystem.alternatingWord a c d).map m).prod =
  ((CoxeterSystem.alternatingWord c a d).map m).prod
```

`SimpleTitsUniqueStatement` says that a dual simple Tits element is unique. The reduction takes
it as the hypothesis `hU`; the unconditional theorem `PinnedDualGroup.braid` supplies it by
`PinnedDualGroup.simpleTitsUnique` of `Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTitsUnique`.

## Route

The dual simple Tits elements are the matrices `D.matrix (D.titsPoint a.2)` of the pinned lifts
of the simple reflections of the split pinning `D.pinning` of the algebraic group `D.group`
(`PinnedDualGroup.isDualSimpleTitsElement_titsPoint` in
`Langlands.Endoscopy.Cover.PinnedDualGroupSimpleTits` shows that they are dual simple Tits
elements; `hU` shows that every other family equals this one). For the pinned lifts the braid
relations are the theorem of Tits proved in the Library as `Langlands.GroupScheme.titsBraid`
(Tits 1966, Theorem 4.4): the alternating products of the two pinned lifts of length
`p.titsBraidExponent a c` agree. Two things remain: the braid exponent of the pinning is the
order `d` of `s_a s_c` in the Weyl group of `P`, and the product of matrices is the matrix of the
product.

## Contents

* `SplitPinning.titsBraidExponent_eq_orderOf p a c`: the braid exponent of a split pinning is
  `orderOf (p.rootDatum.reflection a * p.rootDatum.reflection c)`. The exponent is defined as an
  order in the relative Weyl group; the relative Weyl character action is injective (the torus is
  split) and maps the class of the pinned lift `n_a` to the reflection of the root datum. The
  same fact is a private lemma of `Langlands.GroupScheme.Rational.TitsBraidProof`; this module
  proves it again because it is not exported there.
* `PinnedDualBraid.orderOf_op`: `orderOf (op x) = orderOf x` in the opposite monoid.
* `PinnedDualBraid.orderOf_reflection_mul_of_equiv e a c`: an equivalence
  `e : RootPairing.Equiv A B` of root pairings preserves the order of a product of two
  reflections, `orderOf (A.reflection a * A.reflection c) =
  orderOf (B.reflection (e.indexEquiv a) * B.reflection (e.indexEquiv c))`. Conjugation by the
  weight equivalence of `e` is an injective group homomorphism that maps each reflection of `A`
  to the matching reflection of `B` (`RootPairing.Equiv.weightEquiv_reflection`).
* `PinnedDualBraid.orderOf_weylGroup_ofIdx_mul P a c`: the order of `s_a s_c` in
  `RootPairing.weylGroup P` is `orderOf (P.coreflection a * P.coreflection c)`. The Weyl group is
  a subgroup of the automorphisms of `P`; its map to coweight equivalences (`coweightHom`) is
  injective with values in the opposite group, and sends `s_a` to the coreflection
  `P.coreflection a` (`RootPairing.Equiv.reflection_coweightEquiv`). The opposite group reverses
  the product; inverting it and using that coreflections are involutions
  (`RootPairing.coreflection_inv`) restores the order of the factors without changing the order
  of the element.
* `PinnedDualBraid.map_alternatingWord f a c n`: mapping an alternating word by `f` gives the
  alternating word of `f a` and `f c`.
* `PinnedDualGroup.titsBraidExponent_simpleIndex D a c`: the braid exponent of `D.pinning` at the
  simple indices `D.simpleIndex a.2`, `D.simpleIndex c.2` matched with `a` and `c` is
  `orderOf (s_a * s_c)`. It combines the three order lemmas with the equivalence
  `D.datum : RootPairing.Equiv D.pinning.rootDatum P.flip` and the identity of the coreflections
  of `P` with the reflections of `P.flip`.
* `PinnedDualGroup.prod_map_alternatingWord_titsPoint D a c n`: the product of the matrices
  `D.matrix (D.titsPoint x.2)` along `alternatingWord a c n` is the matrix of
  `D.pinning.titsAlternatingProduct (D.simpleIndex a.2) (D.simpleIndex c.2) n`, since `D.matrix`
  is a group homomorphism.
* `PinnedDualGroup.braid_of_simpleTitsUnique`: by `hU`, each `m a` equals
  `D.matrix (D.titsPoint a.2)`; the two products are matrices of alternating products of pinned
  lifts, of length the braid exponent, and these agree by `titsBraid ℂ D.group D.pinning`.
* `PinnedDualGroup.braid`: the reduction applied to `PinnedDualGroup.simpleTitsUnique`.

## Reference

J. Tits, *Normalisateurs de tores. I. Groupes de Coxeter étendus*, J. Algebra 4 (1966), 96–116,
Theorem 4.4.
