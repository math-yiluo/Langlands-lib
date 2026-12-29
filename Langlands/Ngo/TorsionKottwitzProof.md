# Torsion points and the norm formula

`Langlands.Ngo.torsionKottwitz` proves `TorsionKottwitzStatement`.
It suffices to check membership in $H$ for the inertia classes of the
divided differences $d_g$ of the cocharacter $y$ representing the point
$b=y(\zeta)$ over $L$. In particular, when $H$ is the kernel of a
character, the test proves that the character kills the Kottwitz class of $b$.

The motivation comes from Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Proposition 3.9.7 (p. 53), which describes the image of central components
in inertia coinvariants, and the proof of Proposition 8.2.7 (pp. 147–149),
which tests the restriction of a character to the special fibre component
group. The calculation below derives a sufficient condition from the torus
norm law. Its application to that component group still requires torsion
representatives satisfying the hypotheses.

Let $U$ be the maximal unramified extension of the local field $F$ and
$L/U$ a finite Galois extension splitting the torus $J$. Write
$G=\operatorname{Gal}(L/U)$. The point $b\in J(U)$ extends to $y(\zeta)$
for a cocharacter $y$ over $L$ and a $G$-fixed $\zeta\in L^\times$
with $\zeta^n=1$ for the given positive integer $n$.
Use additive notation for both $A=L^\times$ and $B=J(L)$, and let $e(y,a)$
denote evaluation of a cocharacter. Write $N$ for the sum of the actions of
the elements of $G$. Let $W$ be the inverse image of $H$ under `normLawValue`.
On $e(x,a)$ the latter map has value $v(a)[x]$, where $v$ is the normalized
order on $L$ and the brackets denote the inertia class after extending scalars.

Choose $d_g$ with $n d_g=g y-y$ and $[d_g]\in H$. Since
$gh y-y=(g y-y)+g(h y-y)$, cancellation of the positive integer $n$
on the free cocharacter lattice gives $d_{gh}=d_g+g d_h$. Define
$$
f(a)=\sum_{g\in G} e(d_g,g a).
$$
Equivariance and $n d_g=g y-y$ give
$N e(y,a)=e(y,N a)+f(n a)$. In $f(g^{-1}x)$ replace the index $h$ by
$k=h g^{-1}$. Then $d_h=d_k+k d_g$, so the sum splits into $f(x)$ and
$N e(d_g,x)$. Thus `boundary` gives the following identity for any finite group.
$$
f(g^{-1}x-x)=N e(d_g,x).
$$
Every $e(d_g,x)$ belongs to $W$ because $v(x)[d_g]\in H$.

By `unramifiedClosure_hasDimensionLEOne` and `finite_units_tate_isZero`,
the Tate cohomology of $A$ vanishes.
In degree zero this lifts the invariant $\zeta$ to $a$ with $N a=\zeta$.
The order is invariant, so $n |G| v(a)=0$ and $e(y,a)\in W$.
As $N(n a)=0$, vanishing in degree $-1$ writes $n a$ as a boundary.
Induction on the finitely supported chain, using the last displayed formula
on single entries, gives $f(n a)=N t$ for some $t\in W$.
Thus $e(y,a)-t$ belongs to $W$ and has norm $e(y,\zeta)$.
Injectivity of extension to $L$ identifies its relative norm over $U$
with $b$. By `torusKottwitzExistence` and `torusNormLawAt_iff`, the
Kottwitz class of $b$ is `normLawValue` of this lift, hence belongs to $H$.
