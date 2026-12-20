# Simultaneous Whittaker normalization for the two orders and the inducing Levi

`Langlands.Endoscopy.TwistedGL.rowNormalization` proves
`RowNormalizationStatement`. It gives the common normalization used in
the right rectangle of Theorem 3.4.2 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, §3.4, pp. 72–73. The
normalization on the inducing Levi is that of §1.9, p. 28. The comparison
of Jacquet functionals uses §3.2, pp. 65–66
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

For the given matched rows of tempered factors over a $p$-adic field,
the theorem assumes `JacquetExistence` and the existence of equivalences
between the matching blocks. It chooses the equivalences before quantifying
over descents. Thus the same choice works for every family of quotient
identifications satisfying `IsRowDescent`. Existence of such a descent is
a separate question.

## Normalization on each factor

Write $L_{ij}$ for a nonzero Whittaker functional on block $j$ in row $i$.
`good_exists` obtains it from `RankinSelberg.analyticTemperedWhittakerType`,
using positivity of the block size to write the rank as a successor.
`good_theta` keeps the linear form on the pulled-back representation.
Indeed `entrywiseCharacter_upperTwist` preserves the character because
$\psi\circ c=\psi$. The reversed and permuted forms therefore give nonzero
Whittaker forms $L'_{ij}$ on the matched blocks. `matches_forms` uses the
shape and weight equalities from `matchedRows` and the equality of the
actual block families in `IsMatchedRows` to perform this transport.

If $a$ is an initial equivalence from a matched block to its original
block, then $L'\circ a^{-1}$ is nonzero and Whittaker. Multiplicity one
on the original block gives $L'\circ a^{-1}=dL$ with $d\ne 0$. Taking
$e=da$ gives $L\circ e=L'$ (`scale`). This fixes a scalar separately at
every position.

## The two tensor orders

`product_good` uses `FiniteTensor.productFunctional`. On a pure tensor
its value is the product of the factor values. Choosing one vector detected
by each form proves nonvanishing. At parameter zero the block action is
untwisted, so the character on this product is the product of the block
characters, exactly `leviWhittakerCharacter`.

`normalized` shows that the product is fixed by the composite of pinned
reversal, permutation, transport by equality and the tensor of the $e_i$.
Here `Aligned` records equality of sizes, representations and forms at
corresponding positions. Reindexing leaves the product of values unchanged,
and the factorwise normalization cancels the change of forms.

In row order, `flat_match` uses `permutedFlatten_index_match` to undo the
permutation of the rows. Then `thetaFlatIndex` identifies the simultaneous
reversal of rows and positions within rows with the reversal of the whole
list. This gives `Aligned` for the prescribed refinement $\rho$. For the
second order $r$ the slot permutation becomes $w=r^{-1}\rho\theta(r)$.
`aligned_reorder` uses

$$
 r\bigl(\operatorname{rev}(w^{-1}i)\bigr)
   =\operatorname{rev}\bigl(\rho^{-1}(ri)\bigr).
$$

The same argument for the reordered forms and equivalences proves the
second `IsLeviNormalized`.

## Jacquet values and descent

For each row, `family` selects a Jacquet family from its product functional,
using `Measure.addHaar` throughout. `family_spec` verifies the choice by
`JacquetExistence` and `product_good`. Equal row data give equal choices by
transport. `value` pulls the functional back through `source`, and
`realValue` then uses `yEquiv` at the row's actual real exponents $t$.
Both identifications are representation equivalences, so `realValue_good`
gives a nonzero Whittaker functional on the row standard module.

Let $P_s$ be pinned pullback and $I_s(e)$ the induction of the chosen maps.
`value_pinned_map` applies `pinnedJacquet` to the matched product forms.
`value_pinned` applies it with identity maps. For a section $f$ of the
matched induction these give

$$
 \Omega'(s)(f)
 = \Omega_\theta(\theta s)\bigl(P_s I_s(e)f\bigr)
 = \Omega(s)\bigl(I_s(e)f\bigr).
$$

`realValue_map` specializes to $s_j=\iota(t_j)$ for the inclusion $\iota:\mathbb R\hookrightarrow\mathbb C$ and obtains the
functional identity for `productEquiv`. `row_pinned` identifies the other
transport with `pinnedRowEquiv` by its pointwise section formula, using
that negation commutes with the inclusion of real exponents into $\mathbb C$.

Finally, in `on_levi` take the pinned row equivalence $U$, reindex it by
$\sigma$ and transport it to the matched row data using `along_cast`.
Compose with $E=$ `productEquiv`. The preceding identities show that the
resulting maps preserve the matched row functionals, so `normalized`
applies on the outer Levi. The pinned equation gives $q_\theta U=q$ on
corresponding rows by `isPinnedRows_iff`. The descent equation gives
$qE=bq'$ by `descent_product`. Tensoring the equations and commuting the
maps with reversal and permutation via `PiTensorProduct.map_reindex` gives

$$
 Q\,\mathrm{leviIdentification}(a)
 = \mathrm{leviIdentification}(b)\,Q,\qquad Q=\bigotimes_i q_i.
$$

Here $a$ denotes the composite maps on the row standard modules.
`outer_normalized` thereby supplies `IsNormalizedLeviQuotient` for the
given descent without requiring surjectivity of the row maps.
