# Ascending full derivatives in cases (a) and (c)

Fix a system of tempered labels satisfying `DerivativeSystem.Criterion`, which records the full-multiplicity assertions of Theorem C.4.3, and use `cotValue` for the correction of Lemma 7.1.2. Write $d=2x+1\ge2$, $t=d+2k$, and $m$ for the multiplicity of $(\rho,d)$.

`JacquetAscentStatement` assumes that $m>0$, the full derivative at $d$ is nonzero, and each $(\rho,d+2i)$ has multiplicity one for $1\le i\le k$. For $d=2$, all lengths over $\rho$ must be positive and even. The assertion is that taking the full derivatives at $d,d+2,\ldots,t$ in this order gives a tempered label whose parameter is `residualA`. Its character on a surviving block $(c,e)$ is the old one at $(\rho,e+2)$ if $c=\rho$ and $e+2\in\{d,d+2,\ldots,t\}$, and the old one at $(c,e)$ otherwise. For $k=0$ the sole derivative has order $m$. For $d=2$ the formal length-zero block is absent from both multisets.

`DerivativeSystem.first_nonzero` proves the initial nonvanishing from the local condition (4a) of Lemma 7.2.3. If the positive predecessor is present, both signs have the same nonzero correction. If $d=2$, the formal predecessor has value one and the correction at length two is one. These observations exclude the two exceptional cases of the criterion.

The ascending assertion isolates the part of §7.4 that does not need maximality of $t$ or alternation of the original signs. In §7.6 it also applies to a string starting two lengths higher when the previous block is absent. It is conditional on the derivative criterion and does not assert existence of a classical group realization or a parabolic embedding.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See Lemma 7.2.3 p. 125, the repeated derivative and character formula in §7.4 p. 129 and Theorem C.4.3 pp. 174–175.
