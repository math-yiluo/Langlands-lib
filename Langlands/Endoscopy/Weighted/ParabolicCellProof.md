# Quotient Haar measure on a translated parabolic cell

`Langlands.Endoscopy.Weighted.parabolicCell` proves
[`ParabolicCellStatement`](ParabolicCell.md). The calculation gives the change
of variables $l=l'u'yn_F$ in J.-L. Waldspurger, *Endoscopie et changement de
caractéristique. Intégrales orbitales pondérées*, §5.3, pp. 1787–1788, leading
to (3). The source is `waldspurger-2009-changement-integrales-ponderees`,
SHA-256 `583f1ed637c67f873e3d085b185cbc47efc7767b38c845a674df406e03e4ff51`.
The proof works with one cell and the compatible quotient measures of the
statement. It requires no covering by parabolic cells.

## The ambient measure

Put $P(a,b)=i(a)j(b)$ and $C=P(M\times U)K$. The cell is open since each
$P(a,b)K$ is open. To lift left translation by $P(a_0,b_0)^{-1}$, choose
$d(s)\in U$ satisfying
\[
 j(b_0^{-1})i(s)=i(s)j(d(s)).
\]
The normalization hypothesis gives such a choice. Its composite with $j$
is the continuous map $s\mapsto i(s)^{-1}j(b_0^{-1})i(s)$, so $d$ is
continuous because $j$ is an embedding. With $s=a_0^{-1}a$, the map
$(a,b)\mapsto(s,d(s)b)$ has the required effect on $P(a,b)$. It preserves
$dm\otimes du$ by `MeasurePreserving.skew_product` since the base map and
each fibre map are left translations.

The proof applies
[`CompactFactorization.map_restrict_prod_mul_of_subset`](../../Analysis/Local/CompactFactorizationBochner.md)
with parameter space $M\times U$ and set $C$. After reordering the factors,
$(a,b,k)\mapsto i(a)j(b)k$ pushes $dm\otimes du\otimes dg|_K$ to $c\,dg|_C$.
The multiplier is the mass of $P^{-1}K$. If $i(a)j(b)\in K$, the intersection
hypothesis gives $i(a)\in K$, hence $j(b)\in K$ by cancellation. The converse
uses closure under multiplication. Thus
\[
 c=dm(i^{-1}K)\,du(j^{-1}K).
\]
Both preimages are open and contain the identity. They are compact because
$i$ and $j$ are closed embeddings. Haar positivity and finiteness on compact
sets give $0<c<\infty$.

## Passing to the quotient

Write $\pi:G\to H\backslash G$ and $B=\pi(C)$. Each element of $H$ is
$i(d)$ for some $d\in A$, so left multiplication by it preserves $C$ by
replacing $a$ with $da$. Hence $\pi^{-1}(B)=C$, and $B$ is open since
$\pi$ is open.

The lemma `descend_product` handles a continuous parameter $t(x)$, here
$t(b,k)=j(b)k$. Take a [normalizing function](../../Analysis/Local/QuotientNormalizingFunction.md)
$\rho$ for $H$. For every $x$, the function $m\mapsto\rho(i(m)t(x))$
normalizes $A$ because $e$ transports $da$ to $dh$ and
$i(am)t(x)=e(a)i(m)t(x)$. For any nonnegative measurable $f$ on the ambient
quotient, set $F(g)=f(\pi(g))\rho(g)$. The normalizing function formula
`IsCompatible.lintegral_eq_lintegral_mul_comp` on $A\backslash M$ changes
the integral of $f$ on each quotient slice to that of $F(i(m)t(x))$ against
$dm$. Tonelli's theorem and the ambient measure formula therefore give
$c\int_C F\,dg$. Applying the same normalizing function formula on
$H\backslash G$ to $1_B f$ identifies this with $c\int_B f\,d\omega$.
This determines the pushforward on all measurable sets.

Scaling the product by $c^{-1}$ cancels $c$. Finally, right translation by
$n$ is a homeomorphism preserving $\omega$ by compatibility. It carries
$\omega|_B$ to the restriction to the open image $Bn$. Thus Waldspurger's
$c_1$ is $c^{-1}$ with the compact coordinate still measured by $dg|_K$.
