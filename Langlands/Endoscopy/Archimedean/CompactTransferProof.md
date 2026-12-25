# Simultaneous compact type bounds

`Langlands.Endoscopy.Archimedean.CompactTransfer.compactTransferReduction` proves `CompactTransferReductionStatement` from `Langlands.Endoscopy.Archimedean.CompactTransfer`. This is the support argument of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4–5, pp. 461–464 (`moeglin-waldspurger-2016-twisted-stabilization-1`). It uses the compact and spectral type comparisons, source truncation, injectivity on the stable quotients and the transfer row formula as hypotheses.

Write $q_d$ for the map from target labels to source labels. If the transform of a source test vanishes outside $s$, its transfer to $d$ vanishes at any coordinate $y$ for which $q_d(\operatorname{label}(y))\notin s$. Indeed, every term of the finite row for $y$ uses precisely this source label.

Given a finite compact type bound on the source, choose the finite spectral bound $s$ from the source comparison. Each $q_d^{-1}(s)$ is finite by finiteness of the fibres. Apply the target comparison to this preimage. For each transferred class it produces a class with the same transform admitting a representative with a uniform compact type bound. Injectivity identifies the two classes. Applying this uniform result to a bound witnessing compact finiteness gives the assertion for one test.

Conversely, fix target compact type bounds for all $d$. The target comparisons give finite spectral sets $s'_d$. Take

$$
s=\bigcup_{d\in D}q_d(s'_d).
$$

This is finite since $D$ is finite. Choose a source compact type bound for $s$ before considering any test. Given $f_0$ whose transfers satisfy the specified bounds, cut its transform to $s$ and realize the cut transform by a test $f$ with that source bound. For every $d$, the rows with source label in $s$ have identical summands for $f$ and $f_0$. In the other rows the transfer of $f$ vanishes by the support argument, and the transfer of $f_0$ vanishes because the target label lies outside $s'_d$. Injectivity gives equality of stable classes for every $d$ with this same $f$.
