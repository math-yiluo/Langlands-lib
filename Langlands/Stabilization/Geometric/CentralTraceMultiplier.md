# Trace multipliers on central translates of the unipotent set

`Langlands.Stabilization.Geometric.CentralTraceMultiplierStatement` states
a construction of separating functions for the coefficient extraction in
James Arthur, *A stable trace formula III. Proof of the main theorems*
(`arthur-stable-trace-formula-III`), §9 pp. 129–131. The sums in (9.3)
and (9.4) involve central translates of distributions on the unipotent set,
as in §2 pp. 15–18. The trace construction below is a derived local
criterion. This file states it and does not prove it.

## Statement

Let $H$ be a group and $\rho$ a representation on a finite-dimensional
complex vector space $V$. Suppose $z,y\in Z(H)$ have distinct semisimple
images. Let $G$ be a real reductive group in the sense of
`Langlands.RealReductive.RealReductiveGroup`, with maximal compact $K$,
and $\iota:G\to H$ a homomorphism. Assume that
$g\mapsto\operatorname{tr}(B\rho(\iota(g)))$ is smooth in the exponential
charts of $G$ for every $B\in\operatorname{End}_{\mathbb C}(V)$.

There is an integer $n\ge 0$ for which
$$
 D=\rho(z)-\rho(y),\qquad
 \chi(h)=\operatorname{tr}(D^n\rho(h))
$$
satisfies all of the following.

* $\chi(z)\ne\chi(y)$.
* $\chi$ is invariant under conjugation in $H$.
* $\chi(cu)=\chi(c)$ for every $c\in Z(H)$ and every $u$ for which
  $\rho(u)-1$ is nilpotent.
* For each $f$ in `biKFiniteTestFunctions`, the product
  $(\chi\circ\iota)f$ belongs to the same space, and its closed support
  is contained in the closed support of $f$.

## Why these traces

The difference $D$ is semisimple because its summands commute. Since
$D\ne0$, some positive power has nonzero trace by
`Langlands.RealReductive.isNilpotent_of_complex_power_traces`.
The trace of $D^{n+1}$ is precisely $\chi(z)-\chi(y)$.
Every $\rho(h)$ commutes with $D$, so cyclicity gives conjugation
invariance. The difference between the values at $cu$ and at $c$ is
the trace of the nilpotent operator $D^n\rho(c)(\rho(u)-1)$.
For example, for the standard representation of $SL_2(\mathbb C)$
and $z=I$, $y=-I$, one can take $n=0$. The two values are $2$ and $-2$.

Write $r=\rho\circ\iota$. A two-sided translate of the multiplier is
$g\mapsto\operatorname{tr}(r(k_2)D^n r(k_1)r(g))$. These functions lie
in the image of the finite-dimensional space of endomorphisms under
$B\mapsto(g\mapsto\operatorname{tr}(Br(g)))$. Their products with the
translates of $f$ thus lie in a finite-dimensional space too.

Taking an ambient $H$ allows conjugation there even if the conjugating
element is outside the image of $G$. The statement treats compactly
supported tests on a single real group. Passing to central character
data requires compatible multipliers on the quotient. Applying
`CentralTranslateStatement` also requires control of derivatives of
distributions, the support bound over all translates and the independence
assertions on the relevant test spaces. Values of a function on the
unipotent set alone do not give assertions about its derivatives.
