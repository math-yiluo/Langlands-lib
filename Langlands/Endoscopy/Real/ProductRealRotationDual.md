# Transport of dual signs on elliptic rotations

Fix plane signs $z$ and a chart size $s.\mathrm{NO}=2(m+1)$. Write $\lambda_r$ for the [relative sign character](ProductRealRotationPairing.md) of a marking $r$ of this signature. A signed permutation $b$ carries the weight planes to the coordinate planes by $\sigma_b=$ `planeOrder hn b`. Its action `pushSigns` on dual signs sends $u$ to $u\circ\sigma_b^{-1}$. It fixes diagonal signs, hence induces `pushDual` on the quotient. We write $b_*u$ for this transport, and $b^*r$ for `reorderSigns`.

The identity `rotationLabel_reorderSigns` is

$$
 \lambda_{b^*r}(u)=\lambda_{b^*z}(u)\lambda_r(b_*u).
$$

Indeed, $b^*r/z=(b^*z/z)b^*(r/z)$. Multiplicativity gives the two factors before transport. Reindexing the defining product of `signLabel` by $\sigma_b$ puts the inverse permutation on the dual sign in the second factor. In particular the reference marking contributes even though the pairing uses only relative signs.

## Grouping the numerator

For a chamber $C$ of weights $k_j$, a parity choice $a$ and coordinates $t$, `Chamber.dualAlternant` is

$$
 B_{u,v}(t)=\sum_{\substack{b\in\mathrm{ParityMoves}(a)\\ b_*u=v}}
 \lambda_{b^*z}(u)\,\mathrm{sgn}(b.1)\prod_j(b\cdot t)_j^{k_j}.
$$

Here $u,v$ are sign classes modulo the diagonal. In particular this grouping can put two complementary sign assignments in one summand indexed by $v$. Inserting the identity above and summing first over the transported class gives `Chamber.markedAlternant_label`. It writes the [marked alternant](ProductRealRotationAlternant.md) of the spectral weight $r\mapsto\lambda_r(u)$ as $\sum_v\lambda_r(v)B_{u,v}(t)$.

## Application to characters

Assume `R.IsConnectedRealPoints`, a compact Cartan with `PreconnectedSpace`, a positive system $P$, independent frame forms and a Haar measure on `R.zeroGroup`. Use a [rotation model](ProductRealRotationModel.md) and a complex chart over the given real chart. Suppose the orthogonal section matches a discrete real sum and $C$ at $a$ gives an oriented exponent of that section. Assign to each oriented class the weight $\lambda_r(u)$ for its [spectral signs](ProductRealRotationSpectrum.md) $r$. Let $q$ denote `identityComponentCartanNumeratorSign P P hc`.

For torus coordinates $t$ with $D(t)\ne0$ and a rotation marked by $r$, `Frame.weightedCharacter_label` evaluates the weighted character on every Cartan lift as

$$
 \frac{q}{D(t)}\sum_v\lambda_r(v)B_{u,v}(t).
$$

For `StrongRotation` coordinates and any rotation section, `Frame.RotationSection.transform_label` gives the transform of this family at $w$ as

$$
 \frac{q}{D(t)}\sum_v\left(\sum_{r\in\mathrm{RotationSigns}(z)}\lambda_r(wv)\right) B_{u,v}(t).
$$

Both formulas follow from the marked character and section formulas by substitution. The latter uses multiplicativity and interchanges the two finite sums. The inner sum is `rotationTransform 1` over the fixed signature alone. These identities neither identify the oriented family with a normalized packet nor establish a transfer factor normalization.
