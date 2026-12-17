# Fourier normalization in the quadratic trace decomposition

`Langlands.Endoscopy.SU21.traceMeasure` proves
[`TraceMeasureStatement F E`](TraceMeasure.md) for a quadratic extension
$E/F$ of characteristic-zero nonarchimedean local fields, in independent
universes. The topology on $E$ is its $F$-module topology. The trace-zero
line $E_0$ carries the subtype topology and measurable space. We use the
positive Fourier kernel and the residue-normalized absolute values.

The formulas come from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.7, printed p. 56 just before Lemma 2.7.2 and p. 57
in its first convergence estimate. The PDF `agikms-2410-13504-v3-pdf` has
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
The proof derives the two measure equalities directly from Fourier inversion.

## The skew coordinate

Fix a nontrivial continuous unitary additive character $\psi$ of $F$ and a
self-dual $dx$ for it. A nonzero $\delta\in E_0$ exists by
`exists_ne_zero_add_conjugation_eq_zero`. For any such $\delta$,
`lineMapEquiv` is the additive homeomorphism
\[
 e_\delta(x)=x\delta,\qquad
 e_\delta^{-1}(y)=\frac{\beta(y,\delta)}{\beta(\delta,\delta)}.
\]
The inverse follows from `beta_val`, which identifies the image of
$\beta(y,t)$ in $E$ with $yt$. Continuity follows from continuity of the
scalar embedding, multiplication and trace. This homeomorphism also gives
local compactness and second countability on $E_0$.

Write $a=\beta(\delta,\delta)\ne0$. The pairing in this coordinate is
$a x x'$. To determine the absolute value of $a$, apply
[`residueNormalizedAbsoluteValue_norm`](../../BaseChange/TwistedLocalDescent/DiscriminantWeight.md)
to the image of $a$ in $E$. Its norm is $a^2$ and the image itself is
$\delta^2$, so $|a|_F^2=|\delta|_E^2$. Nonnegativity gives equality of
the absolute values.

By [`map_mul_residueAbsolute`](../../BaseChange/WeylHaarScaling.md),
multiplication by $a$ pushes $dx$ forward to $|a|_F^{-1} dx$.
The general scaling theorem
[`IsSelfDual.scale_of_map`](../../Representation/RankinSelberg/PairFactorCharacterChangeMeasures.md)
therefore gives a self-dual measure $|a|_F^{1/2} dx$ for $x\mapsto\psi(ax)$.
Push it forward by $e_\delta$. The result is regular additive Haar, and
`line_transport` pulls each test function back by $e_\delta$. The pulled-back
function is still locally constant with compact support. Changing variables
in the first Fourier transform identifies it at $e_\delta(x)$ with the
scalar transform at $x$. The same measurable embedding transports
integrability for each of the two transforms. A second change of variables
then gives reflection because $e_\delta(-x)=-e_\delta(x)$.

## Comparing measures at zero

To identify two additive Haar measures $\mu,\nu$ it suffices here to find
one function $G$ for which
\[
 \int\!\int G(x,y)\,d\mu(x)\,d\mu(y)
 =\int\!\int G(x,y)\,d\nu(x)\,d\nu(y)=1.
\]
Indeed, Haar uniqueness up to scale gives $\mu=c\nu$ with $c\ge0$.
The double integral scales by $c^2$, so $c=1$. For `LineSelfDual.unique`
take $G(x,y)=\psi(\beta(x,y))\phi(x)$ with $\phi$ the indicator of a
compact open neighborhood of zero. Each integral is the squared Fourier
transform at zero, hence equals $\phi(0)=1$. Thus every self-dual $dy$ on
$E_0$ equals the measure constructed above for every nonzero $\delta$,
\[
 dy=|\delta|_E^{1/2}(e_\delta)_*dx.
\]

## Half trace and the quotient factor

The additive homeomorphism `traceSumEquiv` is $S(x,y)=x+y$ with inverse
$z\mapsto (\operatorname{Tr}(z)/2,(z-\bar z)/2)$. The mixed terms cancel
under the trace, so
\[
 \operatorname{Tr}\big(S(x,y) S(x',y')/2\big)=xx'+\beta(y,y').
\]
Consequently the character $\chi(z)=\psi(\operatorname{Tr}(z/2))$ gives a
product Fourier kernel. To compare a self-dual measure for $\chi$ with
$S_*(dx\times dy)$, `product_measure` chooses a test function
$\Phi(S(x,y))=f(x)g(y)$ with $f(0)=g(0)=1$. For the product pushforward,
`integral_prod_mul` gives the transform at $S(x',y')$ as
$\widehat f(x')\widehat g(y')$. A second application separates the integral
of this transform into two inversions at zero. Their product equals one,
which is also $\Phi(0)$ for inversion with the self-dual measure. The
double integral comparison proves equality of measures.

Finally let $dz$ be any self-dual measure for $\psi\circ\operatorname{Tr}$.
Scaling the character by $2^{-1}\in E$ gives $\chi$, with self-dual measure
$|2|_E^{-1/2} dz$. Multiplying the resulting equality by $|2|_E^{1/2}$ gives
\[
 dz=|2|_E^{1/2}S_*(dx\times dy).
\]
The argument uses $2\ne0$ in the field and keeps its absolute value even
in residue characteristic two.
