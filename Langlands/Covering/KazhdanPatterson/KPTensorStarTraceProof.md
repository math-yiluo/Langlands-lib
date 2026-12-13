# Character proportionality on block stars

`kpTensorStarTrace` proves `KPTensorStarTraceStatement`. In the setting of that
statement, one nonzero scalar multiplies the product of the supplied block
character values to give the character of the genuine metaplectic tensor
product at `kpLeviStar`. This is the proportionality used in the proof of
Proposition 3.4 of Zou, *Local metaplectic correspondence and applications*.
The argument below obtains the scalar by averaging an endomorphism. It does
not compute its numerical value.

## A comparison of finite-rank traces

Write $G$ for the covered Levi, $N$ for its normal subgroup of blockwise
determinant powers, $\Gamma$ for the product of the block covers and $M$
for the corresponding subgroup of $\Gamma$. Both indices are finite.
Let $\rho$ be the external tensor of the block representations on $V$, $T$
the representation of $N$ on the same space given by the restricted block
tensor, and $\tau$ the metaplectic tensor product on $W$. Write $R=\tau|_N$.
We first work with irreducible $\rho$ and $\tau$ and admissible $\tau$.

The tensor product hypothesis supplies a nonzero intertwiner $T\to R$.
Translate it by representatives for $\Gamma/M$ and the corresponding lifts
in $G$. These are still intertwiners by the conjugation formula. As the action
of each element of $M$ comes from $T$, the finite-index transfer lemma
`translateIntertwinerToProduct_injective` gives an embedding into a product
of copies of $R$. The restriction $R$ is semisimple by the finite-index
restriction theorem. Splitting the embedding gives intertwiners
$a_i:T\to R$ and $b_i:R\to T$ with $\sum_i b_i a_i=1_V$.

Put $A=\sum_i a_i b_i$. Its conjugates by $\tau(x)$ depend only on $xN$.
Their sum over $G/N$ is $G$-equivariant, hence equals $d\,1_W$ by Schur's
lemma for irreducible admissible representations. Suppose finite-rank
operators $P$ on $V$ and $S$ on $W$ satisfy $aP=Sa$ for every intertwiner
$a:T\to R$. For each $x\in G$ choose $w\in\Gamma$ implementing the same
conjugation on $T$. Then $a'_i=\tau(x)a_i\rho(w)^{-1}$ still intertwines,
and $b'_i=\rho(w)b_i\tau(x)^{-1}$ satisfies $\sum_i b'_i a'_i=1_V$. By
cyclicity for finite-rank traces,

$$
\operatorname{tr}(S\tau(x)A\tau(x)^{-1})
=\sum_i\operatorname{tr}(b'_i S a'_i)
=\operatorname{tr}(P).
$$

Summing gives `StarTrace.proportional`, namely
$c\operatorname{tr}(S)=\operatorname{tr}(P)$ with $c=d/[G:N]$ independent
of the two operators.

## From normalized cosets to local characters

Let $H_0$ be the product of the determinant-power preimages in the block
covers. The inclusion $i:H_0\to\Gamma$ and the tensor quotient followed by
inclusion $q:H_0\to G$ are continuous open homomorphisms. The first map is
a finite product of open subgroup inclusions. The second uses the open
quotient of the local power presentation and the openness of $N$.
By `coveredLeviBlockPowerTensor_apply`, every $T\to R$ intertwiner also
intertwines the two pullbacks to $H_0$.

Assume $\rho$ is admissible. For a compact open subgroup $K$ of $H_0$ and
$y\in H_0$, take the integrated operators for the indicators of $i(yK)$
and $q(yK)$, each normalized to have mass one for its own Haar measure.
The normalized indicator formula for a homomorphism identifies both actions
with translation after averaging over $K$ in the respective pullbacks.
Thus these operators satisfy the compatibility above. At the identity we can
choose $K$ so that $i(K)$ fixes a nonzero vector. The first operator is a
projection onto a nonzero finite-dimensional fixed space, so its trace is
nonzero. This proves $c\ne 0$.

`StarTrace.transfer` takes a neighborhood $U$ on which the first distribution
has value $b$ and chooses a compact open subgroup $L$ with $i(yL)\subset U$.
For any test supported in $q(yL)$ choose a compact open $K\le L$ small
enough to give right $q(K)$-invariance. Expand the test into normalized coset
indicators with representatives in its support. Each representative has a
lift in $yL$, so the corresponding first indicator has support in $U$.
The trace identity gives value $c^{-1}b$ on each second indicator. Linearity
and mass one give the local distribution identity for the original test.
This works for every target Haar measure.

## Application to stars

If some block lacks admissibility, the premise supplying block values is
impossible and the scalar can be one. Otherwise external tensor admissibility
and `IsGenuineMetaplecticTensorProduct.isAdmissible` supply both admissibility
hypotheses. `isIrreducible_blockCoverExternal` gives irreducibility of $\rho$.
For the reverse conjugation comparison, lift the projected Levi element
blockwise by sections. The lift and the original element differ by a central
coefficient, hence induce the same conjugation.

The corrected stars form a tuple in $H_0$ because each projects to $x_i^n$.
`hasTwistedCharacterValue_external` with identity twists gives the product
of block values at its inclusion into $\Gamma$. Its image under $q$ is the
assembled block lift. On $x^n$ the supplied comparison cochain equals the
cochain of `kpHilbertFamilyBlockMapData` by `comparisonCochain_eq_on_blockPower`.
The latter is one, so the assembled coefficient is exactly the product of
star coefficients and the image is `kpLeviStar`. The transfer therefore gives
the asserted formula with $u=c^{-1}$. Once local values are supplied, the
argument needs no further use of regular semisimplicity.
