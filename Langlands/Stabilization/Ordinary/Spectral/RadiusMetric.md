# Imaginary size on the support of a matching test

This is a sufficient metric criterion for comparing Arthur, *The Endoscopic Classification of Representations*, §3.2, pp. 134–136, (3.2.3)–(3.2.4), with Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.8.1 (2), p. 1241. The bounds on the two archimedean sizes occur in X.5.3 (ii)–(iii), p. 1207. The final paragraph of X.5.3 after (v), p. 1208, describes the auxiliary central character and the transfer relation on infinitesimal characters. The trace on matching tests is defined in X.5.7 (1), p. 1215. The Gram matrix criterion is an additional calculation.

## Comparing representatives

`NormChart` exposes the split Cartan, cocharacter basis and real change of coordinates in `AdelicSpectralNorms.spec`. Its set of points at $\nu$ consists of the vectors $(\operatorname{Im}\Lambda(b_i))_i$ for all Harish-Chandra representatives of $\nu$ in that basis. `chart_exists` retains a witness of the norm specification and collects all such vectors. For any point $x$ in this set, `NormChart.size` reads off the prescribed imaginary size as $\sqrt{(Ax)\cdot(Ax)}$ using the real metric map $A$.

In `RestrictionMetric`, let $X_a,Y_a$ be lists of vectors in the two coordinate spaces, with metric maps $A,B$. For a pair related by the actual central restriction, require representatives of the form $\sum_a u_aX_a$ and $\sum_a u_aY_a$ for one real vector $u$. This concerns the auxiliary group with its specified central character. The criterion imposes

$$
(AX_a)\cdot(AX_b)=(BY_a)\cdot(BY_b)
$$

for all column pairs. Expanding each squared norm by bilinearity gives the same double sum with factors $u_a u_b$, hence the same nonnegative square root. The column lists may be dependent and the two Cartans may have different dimensions. Any imaginary translation from an auxiliary character must be included in this comparison. For example, a constant column with parameter one must also satisfy the mixed Gram identities.

## Why only related parameters matter

Fix a matching pair of tests at a level containing the bad places. If $\xi$ and its assigned destination are unrelated, `Controls.labels` forces every row entry at $\xi$ and this level to vanish. The pair comparison in `DiscreteSource.Inputs` gives zero for the trace at every outside character. The outside-unit decomposition `adelicUnitSum` gives zero for the entire $\xi$ trace. This proves `related_on_match` by contraposition.

`RestrictionMetric.on_match` compares the two indicators selecting a radius inside the source sums. On nonzero summands the preceding argument permits the Gram calculation. On zero summands the indicators have no effect. This avoids any condition on the value assigned by `dest` away from the contributing rows.

`OrdinaryCover.metric_identity` uses the connected quasisplit identity from `heckeConnected`, the weight comparison on representatives and the preceding equality to annul both terms of `Display.discrepancy` at every matched test. The ordinary diagram inputs, adelic transfer inputs, compatible displays and the realization of the central relation in common metric coordinates remain hypotheses. Existence of individual norm charts alone does not imply compatibility of two chosen metrics.
