# Dilation on adjoint null distributions

`adjointNullHomogeneity` proves `AdjointNullHomogeneityStatement` in
`Langlands.Stabilization.Local.WeightedPadic`. This is the null-cone input
to `singularOrbitalReduction`. Its proof derives a polynomial from the
dimensions of the tangent spaces to adjoint orbits.

Let $\mathfrak g$ be the rational Lie algebra, $V$ its derived algebra,
and $d=\dim_F V>0$. Write $\delta$ for the additive Haar modulus on
$F^\times$. Choose $t$ of norm strictly between zero and one. The scalar
and ordered list in the conclusion are
$$
s=t^4,\qquad c_r=\delta(t)^{2r}\quad(0\le r<d).
$$
Here the positive real roots are viewed in $\mathbb C$. The field modulus
satisfies $0<\delta(t)<1$ by `distribHaarChar_lt_one_of_norm_lt_one`.
Thus $s^n\to0$ and $\delta(s)^d=\delta(t)^{4d}<|c_r|^2$ for every entry.
The dilation of a test is $D_s f(y)=f(s^{-1}y)$.

## Scaling inside the character kernel

Work first on $\mathfrak g$. Put $C_r$ equal to the null directions $z$
with $\operatorname{rank}(\operatorname{ad}z)\le r$. These sets are closed
by continuity of the defining scalar invariants and lower semicontinuity of
rank. They are stable under conjugation and nonzero scalar multiplication.
The proof uses distributions invariant under the kernel of the given
character $\chi$.

For $0\ne z\in C_r$, `nullTriple` supplies an $\mathfrak{sl}_2$-triple
$(h,z,f)$. By `sl2Dilation` there is a rational point $g$ acting on
$(z,h,f)$ with weights $t^2,1,t^{-2}$. The proof also constructs a point
$w$ carrying $f$ to $-z$. Indeed, apply dilation by $2$ to the triple
$$
(h-2bz,z,f+bh-b^2z),\qquad b=-1/3.
$$
The resulting point carries $4f$ to $f+h-z$. Applying the same construction
to the opposite triple gives a point carrying $-4z$ to that same vector.
Their quotient gives $w$. Now $a=gwg^{-1}w^{-1}$ belongs to $\ker\chi$
and carries $z$ to $sz$ (`scale_commutator`).

Write $T=\operatorname{im}(\operatorname{ad}z)$ and assume $\dim T=r$.
The map $E=s\operatorname{Ad}(a^{-1})$ fixes $z$ and preserves $T$.
For $x\in T$ use the pairing
$$
B(x,[z,y])=\kappa_{\mathfrak g}(x,y).
$$
`tangentDual` constructs it with a linear section of $\operatorname{ad}z$
onto $T$. Invariance of the Killing form gives independence of the lift.
A vector in its left radical is central by nondegeneracy on the center
quotient, and it also belongs to the derived algebra, hence is zero.
Thus the pairing identifies $T$ with its dual. It scales by $s$ under
$E$, so `tangentDet` gives $\det(E|_T)^2=s^r$. Taking additive Haar
moduli yields $\delta(\det(E|_T))=c_r$.

## The local comparison

Fix a compact open additive subgroup $M$ of $\mathfrak g$. Points near the
identity lie in $\ker\chi$ and preserve $M$. This follows from openness
of the kernel and compactness of $M$ applied to the action and its inverse.
Call these two conditions on a group element `good`.

`geometry` uses the exponential chart in a generating matrix
representation, the strict derivative of the orbit map, and `normalSlice`
for the triple. Choose a normal complement $W$ to $T$. Take $P_W,P_T$
to be the two projections and $R$ a right inverse of the adjoint map
onto $T$. In exponential coordinates $e$, the map
$$
x\longmapsto e(RP_Tx)^{-1}\cdot(z+P_Wx)
$$
has strict derivative the identity at zero. The strict inverse function
theorem gives a local inverse with derivative the identity at $z$.
Every sufficiently small nonzero normal displacement that remains null
has strictly higher rank by the normal slice theorem. Consequently the
inverse sends nearby points of $C_r$ into $T$, and each such point is
a good translate of $z$.

At a small nonzero scale $b$, the forward chart on $bv$ for fixed $v\in T$
gives a good translate of $z$ in $z+b(v+M)$. Conversely, on any fixed
compact set of $v$, if $z+bv\in C_r$, then $v+M$ intersects $T$ for all
sufficiently small $b$. These statements use the first order remainders
of the chart and its inverse, with the latter estimate uniform on compact
sets (`approx`).

For a distribution $U$ supported on $C_r$ and invariant under $\ker\chi$,
evaluate it on tests $y\mapsto\phi(b^{-1}(y-z))$ along a sequence
$b\to0$. On each fixed coset of $M$ disjoint from $T$ these evaluations
eventually vanish. On a coset meeting $T$ they eventually agree with the
value on $M$, by good translation. Haar measure on $T$, regarded as a
distribution $H$ on $\mathfrak g$, satisfies the same coset identities.

Take $M=L\cap E L$ for a compact open subgroup $L$. Both $L$ and $E L$
are finite unions of $M$-cosets. `proportional` refines both tests and
cross-multiplies the evaluations against $H$, using $H(M)\ne0$. As
$H(E L)=c_r H(L)$, `compare` shows that the evaluation on $z+b E L$
is eventually $c_r$ times that on $z+bL$. Conjugating by $a$ identifies
the former evaluation with the dilation of the latter test. Thus
`remove_top` proves that
$$
U'=U\circ D_s-c_r U
$$
eventually vanishes on the indicators of $z+bL$.

## Rank induction and restriction

When $r>0$, let $\phi$ vanish on $C_{r-1}$. The compact set
$K=\operatorname{supp}\phi\cap C_r$ consists of nonzero points of rank
$r$. Local transitivity by good translates for $L$ makes the preceding
vanishing uniform in the center on a neighborhood in $K$. Compactness
then gives one sufficiently small scale for all of $K$ (`uniform_top`).
At small scales $\phi$ is also constant on cosets of $bL$ by local
constancy and compact support. Multiply the indicator of its support
by $\phi$ and use `latticeCosetSpan` on that indicator.
On cosets meeting $K$ the product with $\phi$ is a multiple of a coset
test annihilated by $U'$. On the other cosets the product vanishes on
$C_r$, which still supports $U'$. This proves that $U'$ is supported on
$C_{r-1}$ (`drop_rank`).

Rank zero forces $z=0$, since a nonzero null direction satisfies
$[z,f]=h\ne0$. The factor with $c_0=1$ kills every distribution
supported there. `annihilate` appends the highest rank factor to the
ordered list on tests, so it acts first on the distribution. Induction
now proves vanishing on the product of the factors.

Finally precompose a covariant distribution on $V$ with restriction of
tests from $\mathfrak g$. The result is invariant under $\ker\chi$.
For nonzero $z\in V$, the rank on $\mathfrak g$ agrees with the rank
on $V$ by the center and derived decomposition, and $z$ lies in the
kernel on $V$. Hence the ambient distribution is supported on $C_{d-1}$.
Restriction commutes with all the factors and is surjective by
`SchwartzBruhat.closedRestrictionSurjective`. This gives the asserted
identity for every test on $V$.
