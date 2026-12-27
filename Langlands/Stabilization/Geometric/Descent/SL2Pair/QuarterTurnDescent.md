# Invariant descent at a quarter turn paired with a shear

`QuarterTurnDescentStatement` specializes the invariant rational sum of Arthur, *A stable trace formula II*, §1, (1.4), using the ordinary orbital normalizations and raw formulas of *A stable trace formula I*, §§1–2, (1.4), (1.6) and (2.4)–(2.6). The comparison with the endoscopic rational sum uses the induction hypothesis for smaller cases in II, §1, p. 15, and the form of (2.8) in §2, p. 25.

The groups are the rational split pair $G=SL_2\times SL_2$ and its explicit connected centralizer model $H$ at $c=(\left(\begin{smallmatrix}0&1\\-1&0\end{smallmatrix}\right),1)$, with trivial central data. The proposition identifies their distinguished levels in coefficient coordinates with the split levels and their inverse images along the model embedding. Take any finite $S$ containing the real and dyadic places. For arbitrary geometric test spaces, distribution bases and coefficient families, it asserts that the product of $c$ with the second-factor shear is nonsemisimple with elliptic semisimple part. Its orbital label $e$ is admissible and elliptic, belongs to the extended elliptic domain and lies outside the unipotent domain. The model shear label $l$ is admissible, elliptic unipotent and extended elliptic unipotent.

The coefficient part assumes conjugation compatibility on the model, ordinary germ transport $R$ with `BasisOn` the ambient ordinary family in the block of $e$, and raw functions satisfying `RawQuarterTurn`, projection at $e$ for the split levels, and `UnipotentSeries.RawSource` for the model levels. In particular the ordinary measured formula and central projection are inputs. The statement identifies the inverse Jordan label of $e$ with $l$ and gives

$$
a^G_{\rm ell}(e)=a^H_{\rm ell}(l)=\sum_d w(d)\,[G^d(\mathbb Q):G_d(\mathbb Q)]^{-1} B(d).
$$

Here `quarterTurnSum` is the finite-support sum over the rational fibre with representative `quarterTurnRep`, rational indicator $w$ and rational component denominator, the index of the neutral centralizer in the full centralizer on rational points. At the quarter-turn class `modelInnerSum` takes the invariant orbit sum selected by the inverse label correspondence, evaluated with the model coefficients. `Function.update` puts this value into **any** function on the fibre at that class, since the other classes have zero indicator.

For any set of elliptic cases containing `modelCase` and satisfying `InductionHypothesis G`, the same ambient invariant coefficient equals the model endoscopic coefficient at $l$ and the sum with model endoscopic coefficients. No assertion about the ambient endoscopic coefficient is included.
