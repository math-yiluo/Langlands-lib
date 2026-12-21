# Anti-genuine averaging of continuous level tests

For a finite coefficient group $A$, a homomorphism $j:A\to G$ into a topological group, and a faithful coefficient character $\varepsilon$, `kpTraceCoefficientAverage` sends a continuous compactly supported test $g$ to

$$
g_1(x)=\frac{1}{|A|}\sum_{a\in A}\varepsilon(a)g(j(a)x).
$$

Each left translation preserves continuity and compact support. Reindexing by $a\mapsto ab$ shows $g_1(j(b)x)=\varepsilon(b)^{-1}g_1(x)$. If a continuous vector-valued function $v$ transforms by $\varepsilon$ under these translations, then $g_1v$ is the ordinary average of the translates of $gv$. Integration against left Haar measure therefore gives the same result for $g_1v$ and $gv$.

On the rank-two covering group modulo the split centre, `jointQuotientAction` and `jointQuotientOperator` express the right regular action and its integral as bounded operators. For a vector in `jointCoverBase`, its orbit transforms as required since every translate still belongs to the genuine discrete subspace. The comparison thus holds after projecting the input to that subspace.

`jointLevelGenuine` applies this character average to `jointLevelTest`, using the roots of unity as coefficient group. By `jointLevelTest_integral`, its operator on genuine discrete inputs is precisely `jointLevelAverage` of the archimedean kernel. This identity explains the averaging normalization and supplies the anti-genuine transformation law for the test without a further scalar factor.
