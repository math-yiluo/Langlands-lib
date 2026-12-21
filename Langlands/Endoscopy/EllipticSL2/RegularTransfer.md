# Regular elliptic transfer independent of representatives

Work in `Langlands.Endoscopy.EllipticSL2`. Let $F$ be a proper normed
field and $T$ the norm-one torus for a nonsquare $d$. Use a common group
Haar measure $\mu$ on $G=\mathrm{SL}_2(F)$ and torus measure $dt$ with a
[compatible family](Haar.md) of quotient measures. For a continuous
compactly supported $f:G\to\mathbb C$, regular $z=a+b\sqrt d\in T$
($b\ne0$) and a nonnorm $u$, `regularTransfer` is
$$
 \kappa(t)\sum_{i=0}^1 \Delta_{v,L}(z,\delta_i)
 \frac{\int_G f(x^{-1}\delta_i x)\,d\mu(x)}{dt(T)},
 \qquad \delta_i=\mathrm{orbitRep}(z,u,i).
$$
Here $t\in F^\times$ is the Whittaker parameter and the [factor](Factors.md)
uses an absolute value $v$ and a complex scalar $L$ for the lambda factor.
The function has value zero at singular points by convention. No extension
or smoothness at those points follows here.

`transfers_regularTransfer` substitutes the [group integral formula](GroupIntegral.md)
into the [ordinary regular transfer equation](Transfer.md).
Under [LocalClasses](Local.md), `transfers_iff_regularTransfer` shows that
for any nonnorm used in the compatible family the equation for a function
$g$ is equivalent to agreement at all regular points with this formula
using **any** nonnorm. This implements the elliptic orbital difference of
T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
pp. 58–59, (2.5.1), with the factor convention of Example 3.37, pp. 74–75
(`singapore-endoscopy-beyond-2024`, PDF pp. 71–72 and 87–88, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

To prove independence and inversion symmetry, `reindex_orbitRep` pairs
the two lists by conjugacy in their common trace fibre. Existence for each
index follows from surjectivity onto the rational classes. Injectivity of
the first enumeration then makes the pairing a permutation. The raw group
integral is conjugacy invariant by left translation, and `factor_isConj`
uses the rational class sign. Finally the factor is unchanged under torus
inversion by `factor_inv`. Reindexing proves `regularTransfer_congr` and
its specialization `regularTransfer_inv`.
