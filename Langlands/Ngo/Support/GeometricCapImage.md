# Cap operators in the image of geometric homology

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 7.5.4
(p. 124), uses a lift from the abelian quotient to act on cohomology.
Lemma 7.7.5 (p. 130) concerns the image of a homological lift under
specialization. `GeometricCapImageStatement` isolates the passage from
the operators of a geometric lift to operators in its prescribed image
on an ambient stalk. It applies to arbitrary bounded constructible
complexes and a morphism $c:H\otimes A\to A$.

Let $Y=\operatorname{Spec}R$ for a strictly henselian local ring with
closed point $y$, and let $X$ and $Y$ have Noetherian underlying spaces.
Use maps $\operatorname{Spec}K\xrightarrow h Y\xrightarrow g X$ for
$K$ algebraically closed of characteristic different from $\ell$.
Assume natural isomorphisms comparing evaluation at $y$ with evaluation
after pullback to $K$, and evaluation at $x\in X$ with evaluation at
$y$ after pullback by $g$. The latter must preserve tensors in the
sense of `capSections.PreservesTensors`.

There is a single linear isomorphism $U$ from the direct sum of the
ordinary stalks of $A$ at $x$ to `pointTotal` of $B=h^*g^*A$.
For any natural identification $e$ of the degree $-1$ stalk at $y$
with `pointDbGrade` in that degree after pullback by $h$, take maps
$$
\mathbf 1[1]\xrightarrow b P\xrightarrow l h^*g^*H.
$$
Write $j$ for `geometricCapMap`, the degree $-1$ map of $l$ followed by
$e^{-1}$ and then the inverse stalk comparison for $g$. Write $d$ for
the pulled action precomposed with $l\otimes 1_B$. For some element
$w$ of the degree $-1$ space of $P$, the identity
$$
U\,\mathrm{derivedCap}(c,x,jw)
=\mathrm{pointCapTotal}(\mathrm{capGenerator}(d,b))\,U
$$
holds on the whole stalk. Here `pointCapTotal` sums the degree-lowering
maps on the geometric point. Only the image of $l$ is prescribed. The
statement neither identifies $w$ with a normalized value of $b$ nor
requires a splitting of a Tate module.
