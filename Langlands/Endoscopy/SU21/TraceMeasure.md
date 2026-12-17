# The measure on the trace-zero line

`Langlands.Endoscopy.SU21.TraceMeasureStatement F E` states the two
normalizations in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, printed p. 56 just before Lemma 2.7.2 and p. 57
in its first convergence estimate. The registered PDF is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

The fields $F$ and $E$ are nonarchimedean local fields of characteristic
zero with Borel measurable spaces. They have independent universes. The
extension is quadratic, with finite dimensionality, separability and the
$F$-module topology explicit. `TraceZero F E` has the induced topology and
measurable space. Its pairing `beta` has value $ty$ in $E$ by `beta_val`
in [Coordinates](Coordinates.md).

Take a nontrivial continuous unitary additive character $\psi$ of $F$ and
an additive Haar measure $dx$ self-dual for the positive kernel. The
statement asserts existence of a regular additive Haar measure $dy$ on
$E_0$ satisfying `LineSelfDual ψ dy`. For every locally constant compactly
supported $\phi$ on $E_0$, this condition requires convergence of both
Fourier integrals and the reflection formula
\[
 \mathcal F\phi(y)=\int_{E_0}\psi(\beta(t,y))\phi(t)\,dt,
 \qquad \mathcal F^2\phi(y)=\phi(-y).
\]

For **every** such $dy$ and every nonzero $\delta\in E_0$, the first measure
identity reads
\[
 dy=|\delta|_E^{1/2}(x\mapsto x\delta)_*dx.
\]
Here `lineMap δ` takes values in the skew line since conjugation fixes
scalars. The pairing in this coordinate is $\delta^2 xx'$, explaining
the factor $|\delta^2|_F^{1/2}=|\delta|_E^{1/2}$.

The second measure identity uses `UnitaryAdditiveCharacter.tracePullback`
for $\psi_E=\psi\circ\operatorname{Tr}_{E/F}$. For every $dz$ self-dual
with respect to $\psi_E$, it requires
\[
 dz=|2|_E^{1/2}(\mathrm{traceSum})_*(dx\times dy),
 \qquad \mathrm{traceSum}(x,y)=x+y.
\]
This is the quotient normalization on $E/E_0$ in the coordinate
$\operatorname{Tr}_{E/F}(z)/2$. The trace of the product of two such sums
is $2xx'+2\beta(y,y')$, so both summands bring a factor $|2|_F^{1/2}$.
The formula retains their product even in residue characteristic two.
These are equalities of measures, giving the normalization before applying
Fubini to an integrable function. This module states the identities and
does not prove them.
