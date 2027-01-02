# A wild norm-one point across a tame cubic extension

`CounterexampleStatement` asserts existence of a single witness to failure
of the preimage equality in `TameLiftedGroupsStatement` in universe zero.
The construction is the field and point example of
`notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`, with the
lower endpoint and a simultaneous interval of failures included.

## Fields, group and point

`CubicLaurentPair` gives valued coordinates on
$F=\mathbf F_4((t))$ and $l=\mathbf F_4((s))$ in which the inclusion
acts by $t=s^3$ on power series. The extension is Galois of degree three,
with tame ramification index three. Each uniformizer has order one in its
own field. `IsQuartic` specifies the Galois quartic $E=F(v)$,
$v^4+v=t^{-1}$, its translations and $N_{E/F}(v)=t^{-1}$.
The group and point are
$$
T=\ker(\operatorname{Res}_{E/F}\mathbf G_m\xrightarrow{N}\mathbf G_m),
\qquad x\in T(F),\qquad \operatorname{coord}(x)=1+tv.
$$
Here `coord` uses the inclusion of the determinant norm kernel.

## Two intrinsic depths and the comparison

Let $K=F^{\rm nr}$ and $L=l^{\rm nr}$. For this very $x$, `HasDepthGap`
requires
$$
x_K\in T(K)^{\rm mc}_r\iff r\le 1/4,\qquad
x_L\in T(L)^{\rm mc}_1.
$$
The rationale is the difference between the lower induced-image and
connected-model estimates and the upper smooth norm test. In particular,
$1/4<1/3$ excludes the lower point at $1/3$, while $3(1/3)=1$ gives
the required upper depth.

`HasLiftFailure` requires compatible scalar towers, a cyclic extension
$L/K$ of degree three with the corresponding order scaling, and actual
building and apartment data as specified in `LiftFailure`. The translates
are identities. For every $1/4<r\le1/3$ the same $x_K$ belongs to the
preimage of the transported upper group at $3r$ and lies outside the
lower group at $r$. These conditions exhibit the failed equality directly.

## Which upper filtration is measured

Kaletha–Prasad, *Bruhat–Tits Theory* (2023), Proposition 12.9.4, pp. 464–465,
uses restriction of scalars in its proof. For
$U=\operatorname{Res}_{L/K}T_L$, the identification $U(K)=T(L)$ leaves
two possible filtration questions. The one here takes the intrinsic
minimal congruent group of $T_L$ at depth $3r$ over $L$. The same-field
comparison uses the group of $U$ at depth $r$ over $K$.

At $r=1/3$ the distinction can also be seen by the norm argument of the
erratum. On a point coming from $K$ the norm $U\to T_K$ gives $x_K^3$.
By functoriality, membership in $U(K)^{\rm mc}_{1/3}$ would place this cube
in $T(K)^{\rm mc}_{1/3}$. Yet in lower quartic coordinates $x^3-1$ has
order three with the quartic order normalized, since $x-1=tv$ has order
three and $x^2+x+1$ reduces to one. This misses the lower congruence
modulo $t$, which has order four. This explanation uses Definition B.10.8
and Proposition B.10.10, p. 690, with the correction of 1 November 2024,
p. 50. The Lean statement asserts the intrinsic depth gap and the lifted
failure. The norm argument explains why the same-field comparison,
Galois stability and the building identification in Theorem 12.9.2 are
unaffected.
