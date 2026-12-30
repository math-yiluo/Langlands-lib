# Matrix differences on a translate of the radical

`unipotentRadicalProduct` proves `UnipotentRadicalProductStatement`. The key
point is that normality lets us move a radical element past any element of
$P(F)$, at the cost of changing the radical element. The two factors of the
product need not commute.

## Two bounds in an ambient representation

Fix a representation of the target component of dimension $m$ and restrict
it along $p$. Write $f$ for the resulting rational matrix map on $P(F)$ and
$a=l(x)$. Set
$$
D=f(a r(y))-1,\qquad X=f(a)-1.
$$
Restriction along $l$ and unipotence of $x$ give $d$ with $X^d=0$.
For a list $L$ of elements of $U(F)$ let $P_L$ denote the ordered product
of the differences $f(r(w))-1$ for $w$ in $L$. Applying
`MatrixRepresentation.hasUnipotentProductBound_of_isUnipotent` to the
restriction along $r$ on the identity test over $\operatorname{Spec} F$
gives a uniform bound. Mapping the entries by the canonical isomorphism of
global sections with $F$ yields $P_L=0$ for $|L|\ge m$
(`rational_product_bound`).

## Combining the bounds

The ring calculation `nilpotent_mul_of_normal` proves by induction on $n$ that
$$
D^{nd}f(z)P_L=0\qquad(n+|L|\ge m,\ z\in P(F)).
$$
The case $n=0$ is the uniform bound. For the step to $n+1$, normality applied
to $z^{-1}r(y)z$ gives $w\in U(F)$ with $r(y)z=z r(w)$. Thus
$$
D f(z)P_L=f(az)P_{w::L}+X f(z)P_L.
$$
Left multiplication by $B=D^{nd}$ kills the first term by the induction
hypothesis, since the new list has length $|L|+1$. Because $B$ commutes
with $D$, a second induction on $k$ gives
$$
D^k B f(z)P_L=B X^k f(z)P_L.
$$
Indeed, after using the splitting formula above, write
$X f(z)=f(az)-f(z)$ and apply the induction hypothesis for $k$ to both
$az$ and $z$. Taking $k=d$ proves the successor step. The empty list with
$z=1$ and $n=m$ now gives $D^{md}=0$. Compatibility of rational matrices
with restriction identifies this difference with the one for
$p(l(x))p(r(y))$ in the original representation. This proves unipotence
in every representation.
