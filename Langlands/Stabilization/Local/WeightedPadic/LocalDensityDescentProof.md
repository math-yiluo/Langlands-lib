# Descent of the distribution to a transverse Lie algebra

`TraceCriterion.localDensityDescent` proves `TraceCriterion.LocalDensityDescent`.
The two hypotheses supply the semisimple chart and the Lie algebra density
criterion. The proof transfers the convolution kernel condition on the group
to the Fourier vanishing condition in that criterion.

## Compact averaging

Fix the distribution $T$, its compact open subgroup $I$ from the kernel
condition, and the semisimple point $s$. Write $R_k(x)=kx\theta(k)^{-1}$.
The continuous complex character $\omega$ has open kernel. Apply
`SemisimpleTwistedChartStatement` with this kernel as the prescribed
neighborhood, so that $T$ is invariant under pullback by $R_p$ for $p$ in
the chart subgroup $P$. Write $Q(z)=s q(z)$ and $W=Q(U\times V)$, with $U$
in the moving space $X$ and $V$ in the transverse Lie algebra $Y$.

For a test $\varphi$ on $Y$, let $b_0$ have value $\varphi(y)$ at $Q(m,y)$
in $W$ and vanish elsewhere. The compact open box permits this extension
by zero, and the assignment is linear. Set $\delta(\varphi)=T(b_0)$.
The key assertion of `productValue` and `descend` is that any test $b$
supported in $W$ with values $a(m)\varphi(y)$ there satisfies

$$
T(b)=\left(\int_U a(m)\,dx(m)\right)\delta(\varphi).
$$

Use the probability measure $\nu$ and maps $\pi,\tau$ in `CompactTwistedBox`.
Compare the two families of tests

$$
F(p)=b\circ R_p,\qquad H(p)=a(\pi(p))\,(b_0\circ R_{\tau(p)}).
$$

For $x=Q(m,y)$ choose $k\in P$ with $x=R_k(Q(0,y))$. The two chart
identities for $pk$ give the same transverse coordinate, hence
$F(p)(x)=H(pk)(x)$. The same identities imply stability of $W$ under $P$,
and applying stability to inverses gives stability of its complement.
Both families thus vanish off $W$. Right invariance of $\nu$ gives equality
of pointwise averages. The families are locally constant as functions into
the space of tests by compactness of $W$ and continuity of the action.
On compact $P$ they have finite range, so `compare` uses `AlgebraicIntegral`
to commute averaging both with point evaluations and with the linear
functional $T$. Applying invariance of $T$ and $\pi_*\nu=dx|_U$ proves the formula.

## Scalar action on the germ

For $a=1_A$ the factor above is $dx(A)$. The hypothesis `TransportsFibers`
maps the fiber over $y$ with moving coordinate in $A$ onto that over $g(y)$
with moving coordinate in $A'$. In `scales`, lifting the test and its pullback
on these two sets gives a pair of group tests related by pullback by $R_k$.
Surjectivity of $g$ and the support of the pulled-back test ensure equality
also outside the transported fibers. The two volumes agree and are finite
and positive, so the scalar of $T$ passes to $\delta$. For the small
exponential actions $k\in P$ gives scalar one. For each triple weight action
the scalar $\omega(k)$ has modulus one. This gives `InnerGerm`.

## From convolution to conic vanishing

Choose a nontrivial unitary additive character. Fix contracting powers $p^l$,
a sequence $a_n$ tending to zero, a compact set $C$ disjoint from `tripleCone`,
and a compact open additive subgroup $N\subset Y$. The chart invariant
$\chi$ separates $(0,C)$ from $\chi^{-1}(\chi(0))$. In `thicken`, compactness
of $\{0\}\cup\{p^l:l\geq 0\}$ and $C$ gives one compact open subgroup
$J\subset X$ such that all $(p^l m,y)$ for $m\in J$, $y\in C$ lie in a
compact set disjoint from this invariant fiber. Thus if $p^l(x+N)\subset C$,
the entire rescaled coset of $(0,x)$ modulo $J\times N$ lies in that set.

By the compatibility $B(z,(0,y))=\beta(z_2,y)$ and symmetry, `split` writes
the annihilator of $J\times N$ as $R\times K$, where $R$ is its first
projection and $K=N^\perp$ for the transverse pairing. For all sufficiently
large $n$, $a_n R\subset U$ and $a_n K\subset V$. The Fourier formula for
$1_{x+N}$, evaluated at $a_n^{-1}y$, gives a test $\varphi$ supported in
$a_n K$. With moving factor $1_{a_n R}$, `translatedTest` gives a group
test $b$ supported in the target of $q$, satisfying

$$
b(q(z))=1_{R\times K}(a_n^{-1}z)\,\psi(B(a_n^{-1}z,(0,x)))\,dy(N),
\qquad T(L_s b)=dx(a_n R)\,\delta(\varphi).
$$

Choose a compact open subgroup near zero in the domain of $e$ mapped into
$I$. The uniform conclusion of `twistedTranslationTest` applies to the
preceding phase test. For each $g$ it gives $k=e(w)\in I$ with
$b(jgkg^{-1})=r b(j)$ for all $j$ and some $r\ne 1$. In `cancel`, right
translation by $gkg^{-1}$ multiplies the integrand of $(L_s b)*1_{gI}$
by $r$ because the subgroup indicator is unchanged. The group Haar measure
is right invariant by the rational reductive modular character formula,
so the convolution vanishes. The kernel hypothesis now gives $T(L_s b)=0$.
The nonzero moving volume cancels. This proves `ConicTestVanishing`, with
the threshold in $n$ independent of $l$ and $x$ subject to the coset condition.

## Lifting the density

Apply `ConicGermDensityStatement` to $\delta$ and take a compact open subgroup
$S\subset V$ inside the neighborhood of agreement with the resulting
integrable function $d$. Choose a measurable representative $d'$ and put
$D(x)=d'((Q^{-1}x)_2)$ on $W$, zero elsewhere. The restricted product
measure identity of the chart and finiteness of $dx(U)$ give integrability
of $D$ on the group (`density`). For a product test whose transverse factor
is supported in $S$, the factorization formula and product integration give
$T(b)=\int bD\,dg$. For any test supported in $Q(U\times S)$, `recover`
transports it to $X\times Y$ and uses `SchwartzBruhat.exists_tensor_expansion`.
Cutting each transverse factor down to $S$ preserves the sum on the box and
allows use of the product formula term by term. The set $Q(U\times S)$
is open and contains $s=Q(0,0)$, as required.
