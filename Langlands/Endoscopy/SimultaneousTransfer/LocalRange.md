# Extended and projected images in local coordinates

`localRange` proves `LocalRangeStatement` of [LocalImage](LocalImage.md).
This is the image part of Mœglin and Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, Proposition I.4.11(i), pp. 95–96, in
the form of the argument of I.4.12, pp. 96–101
(`moeglin-waldspurger-2016-twisted-stabilization-1`). It holds under the
hypotheses of the statement: `RowLaws`, a compatible `LocalFamily` over a
nonarchimedean local field of characteristic zero, a `Grading`, individual
transfer existence on the proper pairs (`LowerExists`) and on the elliptic
coordinates (`TopExists`), the source grading, the target leading
inclusion, proper cuspidal lifting and the local comparison of
[Elliptic](Elliptic.md).

## Notation

Write $D$ for `Z.diagram`, $L$ for `Z.layers`, $m$ for the normalized
rows `Z.rows` and $T$ for `Z.transfer`, the product of the individual
transfers on the elliptic coordinates. The theorem asks for one linear map
$U$ from source classes to extended families such that

* `L.Comparison T U` holds: the top coordinates of $U x$ are $T x$, the
  proper coordinates are the individual transfers of the constant terms,
  and $U x$ is invariant and satisfies the relevant and irrelevant
  restriction equations;
* the range of $U$ is `D.simultaneous`;
* the range of $T$ is `D.projected`.

## The Lean proof

The proof composes five results of the Library.

1. **Row identity of $T$.** `LocalFamily.transfers` gives
   `D.Transfers m T`: each component of $T$ realizes the normalized rows of
   its elliptic coordinate.
2. **Extension.** `localRowComparison` (from
   [LocalRowComparison](LocalRowComparison.md)) gives
   `L.RowComparison m` for the compatible family. With coverage
   (`LocalFamily.covers`) and the row identity of $T$,
   `comparisonFromRows` (from [ComparisonFromRows](ComparisonFromRows.md))
   produces $U$ with `L.Comparison T U`. The additional restriction
   equations in its conclusion are not needed.
3. **Cuspidal lifting.** `cuspidalGluing` (from
   [CuspidalGluing](CuspidalGluing.md)), applied to the assumed local
   comparison, stable determination (`LocalFamily.determination`) and the
   row identity of $T$, gives
   $D.\mathrm{cuspidalTarget} \subseteq T(D.\mathrm{cuspidal})$: every
   automorphism-fixed stable cuspidal family is the transfer of a cuspidal
   class.
4. **Projected image.** `filteredImage` (from
   [FilteredImage](FilteredImage.md)) takes the source grading, the target
   leading inclusion, proper lifting, the comparison of step 2 and the
   inclusion of step 3. It gives
   $\operatorname{im} T = D.\mathrm{projected}$ by lifting successive
   leading terms down the Levi filtration, the cuspidal inclusion handling
   the last stage.
5. **Extended image.** `Layers.Comparison.extended_range` (from
   [SimultaneousEquiv](SimultaneousEquiv.md)) uses coverage and the
   projected image to give $\operatorname{im} U = D.\mathrm{simultaneous}$.
   Comparison makes every value $U x$ simultaneous. Conversely, given a
   simultaneous family $y$, lift its projection under $T$ to a source class
   $x$. Then $U x$ has the same projection as $y$, and coverage makes the
   projection injective on simultaneous families, so $U x = y$.

The same $U$ therefore satisfies the comparison and both range
assertions. Individual transfer existence on the elliptic coordinates
enters only through the definition of $T$. Individual transfer existence
on the proper pairs enters through the layers $L$, whose proper transfers
it chooses, and through `localRowComparison`.

The theorem depends only on the axioms `propext`, `Classical.choice` and
`Quot.sound`.
