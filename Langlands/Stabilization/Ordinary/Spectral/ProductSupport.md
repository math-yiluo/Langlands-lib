# Local support of a compound transfer row

Arthur, *A stable trace formula I*, §6, p. 85, (6.4)–(6.5), and pp. 88–89, Proposition 6.4 and (6.6), uses local inversion and vanishing in passing to the full expansion. This calculation concerns the finite unitary part at height zero in `ProductInversion`. Its input from Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.4.6–8, pp. 1197–1200, is the regular limit comparison on each branch, with the extra product hypotheses of `ProductInversion`.

## Reading off the coefficient

For a place $v$ and local ordinary label $b$, `PlaceInverse.probe` chooses a test of trace one at $b$ and zero at the other labels of the block. `entry` evaluates the stable row on its transfer, with all the Haar and matching factors of `PlaceInverse`. `entry_padic` proves that this value is the corresponding coefficient `PadicCharacters.Rows.delta` by evaluating the character expansion on that test.

Fix a tuple $j$ of local rows. Write $e_{v,j_v}(b)$ for the entry. Applying `ProductInversion.inducing` to a product of probes for the labels of a displayed class $\rho$ gives

$$
\Delta_j(\rho)=\prod_{v\in V} e_{v,j_v}(\rho_v).
$$

All other classes drop out by injectivity of the label map. If the tuple of labels is absent, the same calculation gives zero on the entire ordinary side. Thus `support` identifies the product of the supports of these local entries with the image of the nonzero compound coefficients, with a unique preimage for each such tuple.

## Vanishing and the converse

`delta_zero_iff` proves that the whole compound coefficient row is zero precisely when at least one local transfer row vanishes on **all** local tests. One direction follows from the product calculation and the support bound. In the other direction, if every row is nonzero, choose a test at every place with nonzero row value. Their product contradicts the inducing identity for a zero coefficient row.

For a surviving branch, replace just one of these tests by a test in the common kernel of the ordinary local traces. All ordinary terms then vanish. The product formula forces the selected local row to vanish on the replacement test. Subtracting a linear combination of probes therefore proves `local_expansion` on every local test. In this case the individual entries are independent of the isolating tests.

`zero_of_orbital` supplies one sufficient condition for a local zero. If the matching rows all vanish and the regular evaluations determine the target quotient, transfer itself vanishes. `transferred_zero` propagates a local zero to the full translated sum on ambient tests through `CompoundBranch.transferred_eq`. These results do not identify geometric nonrelevance with vanishing of the matching rows in general. In particular, the auxiliary descent case of Proposition 6.4 still needs its own argument.
