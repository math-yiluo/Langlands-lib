# Proof of the ordinary global weight identities

`ordinaryLeviWeights` proves `OrdinaryLeviWeightsStatement`. It supplies the global specialization in the argument for Lemma 10.2 of James Arthur, *A stable trace formula I. General expansions*, pp. 133–134. The orbit count itself is `leviRearrangement` in `Langlands.Stabilization.Geometric.LeviRearrangementProof`.

## The component order of an untwisted group

For a subgroup $U$, `neutral U` is the image of the identity component of $U$ under the subtype map. By `connectedComponentIn_eq_image` it is the connected component of $1$ in the set $U$, so it is connected. In the untwisted group `L.untwisted` the twist is the identity matrix, so the centralizer of the twist is the whole group. Consequently `kappaG L.untwisted` equals `neutral (fixedG L.untwisted)`. This group is connected, so its identity component is the whole group and `componentOrder (kappaG L.untwisted) = 1`.

Substituting this order into `arthurCoefficient` and casting to the complex numbers gives, for global data $A$ on a datum $D$,
$$
\texttt{arthurCoefficient}\,A=\frac{k(A)}{c(D)\,|\operatorname{Out}(D)|},
$$
where $c(D)$ is `barredCentreOrder D` and $|\operatorname{Out}(D)|$ is `Nat.card D.Out`.

## The three coefficients

- For $A$ on the ambient datum, rewrite $k(A)$ by `kernelG`, $c(D)$ by `centerG`, and the cardinality of `D.Out` by the bijection `outG` with `X.outer.group`. The result is `X.groupCoefficient` by definition.
- For $B$ on the Levi datum, first replace $k(B)$ by $k(A)$ using `descent`, then use `kernelG`, `centerR`, and the bijection `outR` with `X.restrict.ker`. The result is `X.leviCoefficient`.
- The ambient datum is elliptic (`T.A.elliptic`), which selects the nonzero branch of `iLevi`, namely $c(D)^{-1}c(E)$. By `centerG` and `centerR` this is `X.extensionCoefficient`, the ratio $c_R/c_G$ of `X.centerR` and `X.centerG`, with the Levi order in the numerator.

## Orbit sums

Rewriting the three coefficients by these identities turns the two weight functions in the statement into the definitions of `leftWeight` and `rightWeight` for each pair class. The orbit-sum part of `leviRearrangement` then applies with the given label identifications. For every finitely supported family on the pair classes it gives finiteness of both families on the original labels and equality of their sums.
