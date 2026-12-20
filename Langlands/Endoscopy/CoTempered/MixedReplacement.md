# The replacement of the repeated block in case (c)

`Langlands.Endoscopy.CoTempered.MixedReplacementStatement` gives the finite
block calculation for the transition on pp. 132–133 and 135 of AGIKMS.
It uses the same `MixedBlocks` as [the mixed induction statement](MixedInduction.md).
The original tempered multiset `φ` uses natural lengths as in
[the derivative system](NeighborSign.md). `natBlocks` forgets positivity to
compare the two descriptions.

## Endpoints and multiplicities

Write $d=2x+1$, $t=2y+1$, $m=k+2$. The statement takes $2\le d\le t$
with equal parity, multiplicity $k+2$ at $(\rho,d)$ and an occurrence of
$(\rho,t)$. In Lemma 7.2.3(4c) the multiplicity is even and the character
values at $d$ and $d-2$ are opposite, with formal value $1$ at zero.
This calculation of multisets works independently of those two character
and multiplicity restrictions. The selection of case (c) and the
representation-theoretic interpretation require them.

The deletion `removed` consists of $k+1$ copies at $d$ and one at $t$.
The proposition asserts it is contained in `φ`, even if $t=d$. For
`B = R.blocks` the asserted identity in natural lengths is

$$
  \operatorname{natBlocks}(B.\mathrm{base}) + \mathrm{removed}
     = \phi + \mathrm{lower}.
$$

Here `lower` adds $k$ copies at $d-2$ if $d>2$ and is empty at $d=2$.
The original lengths are positive. The identity therefore also checks
that passing to positive lengths in `blocks` introduces no extra length
one. Every original block on this line in $[d,t)$ survives, since at $d$
one copy remains when $d<t$. This is the membership needed for the shifted
character in Lemma 7.6.2.

## Dimensions and type

`B.base` represents $\phi_{\sigma'_0}$. The Deligne factor precedes the
Arthur factor in `B.residual`, which represents $\widehat\psi'_0$. The
new block is $(\rho,d-1,2)$. The original side $\psi'_0$ has the switched
block $(\rho,2,d-1)$. `R.ambient` gives $\widehat\psi'$ by adjoining the
GL block on the plus side and its conjugate dual on the minus side.
`swap` interchanges the special linear factors throughout. The degree
function weights each block by its two lengths and the supplied Weil
dimension. With $\dim\rho>0$ the positive drop is

$$
  ((k+1)d+t-k(d-2)-2(d-1))\dim\rho
  =2\left(k+1+\frac{t-d}{2}\right)\dim\rho.
$$

The statement gives the residual and ambient identities and preservation
of the ambient degree by the switch. It uses conjugate self-duality of the
GL label and of $\rho$.

For the type test, `allowed b r` is a predicate on a Weil class and the
residue modulo two of a single length. Two lengths $a,b'$ have the same
parity contribution as the single length $a+b'-1$, since their exponents
in the sign are $a-1$ and $b'-1$. Thus `Restricted` checks self-duality,
the type test and Arthur length one or two. These conditions hold on the
residual side under the stated original block tests. The ambient assertion
also requires the GL type test. This is the shape restriction of Corollary
4.5.3 on the **hatted** side. Applying that corollary also requires an
actual parameter and Hypothesis 4.4.2, including the proper Levis.

Finally, if the GL length has the parity of $d$ whenever the two Weil
classes coincide, the correction of Corollary 4.4.5 agrees for `φ` and
`B.extend B.diagonal`. This is a statement about `correction` in block
coordinates. For $d>2$ diagonal restriction adds the two lengths $d,d-2$,
restoring the number of blocks over $\rho$. For $d=2$ the missing length
zero cannot affect the correction at an even GL length. A different Weil
class is unaffected by the replacement. The GL pair adds two copies.
The assertion concerns the diagonal count and leaves the identification
with the infinitesimal pair statistic and the gamma quotient separate.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
Lemma 7.2.3 p. 125, §7.6 pp. 132–133 and Lemma 7.6.2 pp. 135–136,
Corollaries 4.4.5 p. 91 and 4.5.3 p. 97. The displayed degree calculation
and multiset formulation are derived from these block decompositions.
