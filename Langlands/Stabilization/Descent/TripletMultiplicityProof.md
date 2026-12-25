# Counting by the common stabilizer

`tripletMultiplicity` proves `TripletMultiplicityStatement`, the subgroup
calculation in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VI.6.5, equation (4), pp. 709–710. Use the notation of
[the statement](TripletMultiplicity.md): $P$, $B$, $Z$ are the dual group,
the automorphism group and the fixed centre of the first datum, and
$M,H,A,U$ are the images under $\iota$ of the second ambient dual group,
the second endoscopic dual group, its automorphism group and the second
fixed centre.

## Index formulas

For $T,P\le B$ with $T$ normalizing $P$, the second isomorphism theorem
identifies the cosets of $T\cap P$ in $T$ with those of $P$ in $TP$
(`productIndex`). The tower through $TP$ gives `indexStep`,

$$[B:TP][T:T\cap P]=[B:P].$$

Multiplying by $[T\cap P:J]$ for $J\le T\cap P$ and using the tower
through $T\cap P$ gives `indexComparison`,

$$[B:TP][T:J]=[B:P][T\cap P:J].$$

Both computations hold for `relIndex`, which is zero for an infinite
index, before knowing finiteness. The two intersection lemmas
`intersectProduct` and `productIntersect` are the modular identities
$T\cap(PZ)=(T\cap P)Z$ for $Z\le T$ and $PZ\cap T=P(Z\cap T)$ for
$P\le T$, when $P$ normalizes $Z$; they are proved with set
multiplication of subgroups.

## Application to the two counts

Take $J=HZ$. In `firstCount` use `indexComparison` for $PZ$ in place of
$P$; here $T\le B$ normalizes $PZ$ because $B$ normalizes both $P$ and
$Z$. We have $T(PZ)=TP$, and $T\cap(PZ)=(T\cap P)Z$ since $Z\le T$.
Also $J\cap(T\cap P)=H$ by $Z\cap P\le H$. Since $T$ normalizes $H$ and
$Z$, the subgroup $T\cap P$ normalizes $J$, and the second isomorphism
theorem for $T\cap P$ and $J$ gives
$[T\cap(PZ):J]=[(T\cap P)J:J]=[T\cap P:H]=w'$. This proves
$n_1d=b_Dw'$, as $b_D=[B:PZ]$ by definition of `barredAutOrder`.

In `secondCount` put $Q=T\cap M$. Use `indexStep` twice to obtain

$$[N:TM][T:Q]=[N:M],\qquad [A:QU][Q:J]=[A:HU].$$

For the first use, $T\le N$ normalizes $M$. For the second use,
$Q\le A$ normalizes $HU$, and $Q(HU)=QU$ because $H\le Q$, while
$Q\cap(HU)=H(Q\cap U)=J$. The last equality uses $U\cap T\le HZ$ and
$Z\le U\cap Q$, which holds since $Z\le T$ and $Z\le U\le M$.
Multiplying the two identities and using the tower $[T:J]=[T:Q][Q:J]$
gives $n_2d=w[A:HU]$.

## Matrix subgroups and cancellation

The hypotheses of the two counts that the statement does not list come
from the endoscopic data. The endoscopic dual group is normal in its
automorphism group (`autNormalizes`). A fixed central element $x$
centralizes all lifts in the L-group, so it centralizes, hence
normalizes, the endoscopic subgroup. Conjugation by the twist preserves
the dual centre, as is seen by conjugating a test element in the
opposite direction (`twistCentral`). Thus the factor
$x\widehat\theta(x^{-1})$ is central, and
$x\widetilde s x^{-1}=x\widehat\theta(x^{-1})\widetilde s$ shows that
$x$ belongs to the automorphism group (`fixedAut`). The ambient dual
group normalizes the fixed centre because it centralizes it
(`normalizesFixed`).

For the second datum these facts are transported through $\iota$:
images of inclusions are inclusions, and the image of a normalizer lies
in the normalizer of the image. This gives $H,U,A\le M$, $U\le A$, and
that $A$ normalizes $H$ and $U$. Since $\iota$ is injective, the index
$[A:HU]$ of the images equals `barredAutOrder E` $=b_E$, so
$n_2d=wb_E$.

The two products $b_Dw'$ and $wb_E$ are nonzero by hypothesis. Hence
each of $n_1,n_2,d$ is nonzero. Multiplying both sides of the desired
identity by $d$, substituting the two product formulas, and cancelling
$d$ proves (4) without division.
