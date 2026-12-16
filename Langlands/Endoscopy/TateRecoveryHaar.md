# Multiplicative Haar measure for Tate integrals

`Langlands.Endoscopy.TateRecovery.multiplicativeHaar` proves
[`MultiplicativeHaarStatement`](TateRecoveryStatement.md). Let $F$ be a
nonarchimedean local field of any characteristic and $\mu$ a regular additive
Haar measure on $F$. Write $i:F^\times\hookrightarrow F$ for the inclusion
and $r$ for the pullback of $\mu$ along $i$. With the Borel structures on
both spaces, the [measure](TateRecovery.md)

$$
d^\times x = |x|_F^{-1}\,dr(x)
$$

is Haar on $F^\times$. Here $|\cdot|_F$ gives a uniformizer the value $q^{-1}$
for residue cardinality $q$. This is the convention in Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups*, §2.7, pp. 55–56, immediately before Lemma 2.7.1
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The Haar property holds for every normalization of $\mu$.

## Proof

Let $\delta(a)$ be the additive Haar modulus of multiplication by $a\in F^\times$,
so $\mu(aE)=\delta(a)\mu(E)$. The inclusion $i$ is an open embedding.
[Local field topology](../Group/GL/LocalFieldTopology.md) supplies Hausdorffness
and second countability of $F$ and total disconnectedness of $F^\times$.
Thus [`UnitConjugation.unitHaarDensity`](../HarmonicAnalysis/UnitConjugation/UnitHaarDensity.md)
gives a positive locally constant weight $w(x)=\delta(x)^{-1}$ for which
$w\,dr$ is Haar. Indeed, left multiplication by $a$ pushes $r$ forward to
$\delta(a)^{-1}r$, while $w(a^{-1}x)=\delta(a)w(x)$. The two factors cancel.
Continuity of the weight gives finiteness on compact sets, and positivity
preserves positive mass on nonempty open sets.

The scalar identity
[`HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue`](../HarmonicAnalysis/HarishChandraSchwartz/RationalMinimalModulusDeterminant.md)
gives $\delta(x)=|x|_F$. Since $x\ne 0$, this value is positive and
`ENNReal.ofReal` commutes with its reciprocal. The resulting equality of
weights on every unit identifies `multiplicativeMeasure μ` with the Haar
measure $w\,dr$.
