# The Hasse principle for first cohomology over number fields

`Langlands.GroupScheme.numberFieldHassePrinciple` proves the published
`Langlands.GroupScheme.NumberFieldHassePrincipleStatement.{u}` of
[NumberFieldHassePrincipleStatement](NumberFieldHassePrincipleStatement.md) for every
universe `u`, with no further hypotheses.

Let \(F\) be a number field and \(G\) a group scheme over \(F\) that is semisimple and simply
connected, or semisimple with trivial centre, or isomorphic to the isometry group of a
nondegenerate quadratic form on \(F^m\). Let \(L/F\) be a finite separable field extension
and \(\xi_1, \xi_2\) cocycles of \(G\) on the cover \(\operatorname{Spec} L \to
\operatorname{Spec} F\). If, at every place \(v\) of \(F\), archimedean or finite, the
pullbacks of \(\xi_1\) and \(\xi_2\) to the cover \(\operatorname{Spec}(F_v \otimes_F L) \to
\operatorname{Spec} F_v\) differ by a twist, then \(\xi_2\) is the twist of \(\xi_1\) by a
point of \(G\) over \(\operatorname{Spec} L\).

## Source

This is the number-field case of J. S. Milne, *Algebraic Groups* (Cambridge University Press,
2017), Theorem 25.64, printed p. 562 (source ID `milne-2017-algebraic-groups`, SHA-256
`899b0f44f3c3ccfbaf5ed1cf9c180be7a8016b1c0e9709ca0c206304e5bd1cd0`): injectivity of
\(H^1(k, G) \to \prod_v H^1(k_v, G)\) for (a) semisimple simply connected \(G\), (b)
semisimple \(G\) with trivial centre and (c) \(G = O(\varphi)\) for a nondegenerate quadratic
space. The statement's Markdown records how the Lean statement encodes this theorem. Milne
refers to Harder (1966) and Chernousov (1989, type \(E_8\)) for (a), and to Theorem 25.63 and
Platonov–Rapinchuk, *Algebraic Groups and Number Theory* (1994), Chapter 6, for (b) and (c).

## Proof

The theorem is the term

```lean
numberFieldHassePrinciple_of_absolute
  numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel
  Langlands.numberFieldQuadraticIsometry
```

It applies the reduction `numberFieldHassePrinciple_of_absolute` of
[NumberFieldSimplyConnectedCenterModel](NumberFieldSimplyConnectedCenterModel.md) to two
published theorems:

| Input | Theorem | Module |
| --- | --- | --- |
| Hasse kernel for absolutely almost-simple simply connected groups on finite Galois covers | `numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel` | [NumberFieldAbsolutelyAlmostSimpleHasseKernelProof](NumberFieldAbsolutelyAlmostSimpleHasseKernelProof.md) |
| Hasse–Minkowski isometry theorem for nondegenerate quadratic forms | `Langlands.numberFieldQuadraticIsometry` | [NumberFieldQuadraticIsometryProof](../../LinearAlgebra/NumberFieldQuadraticIsometryProof.md) |

The reduction `numberFieldHassePrinciple_of_absolute` proceeds as follows; each step is a
published theorem.

1. **Centre models.** `numberFieldAbsolutelyAlmostSimpleAdjointCenter`
   ([NumberFieldSimplyConnectedCenterModel](NumberFieldSimplyConnectedCenterModel.md)) shows
   that the kernel of a simply connected cover of an absolutely almost-simple adjoint group
   over a number field is isomorphic to one of four arithmetic models: roots of unity, a finite
   split product of them, torsion of a Weil-restricted multiplicative group, or its norm-one
   torsion. `numberFieldHassePrinciple_of_absolute_and_center`
   ([AdjointHasseCenterReduction](AdjointHasseCenterReduction.md)) takes this as input.
2. **Simply connected kernel.** `numberFieldSimplyConnectedGaloisHasseKernel_of_absolute`
   ([SimplyConnectedHasseAbsolute](SimplyConnectedHasseAbsolute.md)) extends the absolutely
   almost-simple kernel to every simply connected group, through Weil restriction of
   almost-simple factors and the finite product reduction.
3. **Adjoint kernel.** `numberFieldAdjointGaloisHasseKernel_of_center`
   ([AdjointHasseCenterReduction](AdjointHasseCenterReduction.md)) chooses a simply connected
   cover of an absolutely almost-simple adjoint group, applies the arithmetic kernel theorem
   for its centre model and extends the result to every adjoint group by the adjoint Weil and
   product reductions.
4. **Finite Galois covers.** `numberFieldGaloisHassePrinciple_of_arithmetic`
   ([NumberFieldHasseKernelReduction](NumberFieldHasseKernelReduction.md)) treats the simply
   connected and adjoint cases by descending the inner form of the first cocycle and applying
   the corresponding kernel to the difference cocycle, which is locally trivial. The
   orthogonal case is `numberFieldOrthogonalGaloisHasse_of_quadratic`
   ([NumberFieldOrthogonalHasseReduction](NumberFieldOrthogonalHasseReduction.md)), which
   uses the quadratic isometry theorem.
5. **Finite separable covers.** `numberFieldHassePrinciple_of_galois`
   ([NumberFieldHasseGaloisReduction](NumberFieldHasseGaloisReduction.md)) embeds a finite
   separable extension in a finite Galois one and descends the cohomology relation, giving the
   published statement.

The proof depends only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
