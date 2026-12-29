# The Fourier transform of one regular orbital integral on the regular locus

`OrbitRegularDensityProof.orbitRegularDensityByVanishing` proves
[`OrbitRegularDensityStatement`](OrbitDensityReduction.md). Write $R$ for the regular
semisimple locus of $\mathfrak g(F)$ and $gY$ for $\operatorname{Ad}(g)Y$.
Fix $X\in R$. With the invariant pairing $B$, character $\psi$ and self-dual
measure $dY$ of the [kernel data](Comparison.md), put
$$
  D(f)=J_G(X,\widehat f),\qquad
  \widehat f(Q)=\int_{\mathfrak g(F)}\psi(B(Y,Q))f(Y)\,dY .
$$
The formula uses the positive sign as in [the Fourier transform on tests](FourierProof.md).
We construct an invariant function $\theta$ equal to zero outside $R$ and
locally constant at every point of $R$, with
$$
  D(f)=\int_{\mathfrak g(F)} f(Y)\theta(Y)\,dY
  \qquad (\operatorname{supp} f\subseteq R).
$$
The [statement page](OrbitDensityReduction.md) explains the connection with
Harish-Chandra's regularity theorem. The argument here uses cancellation under
small conjugations. It makes no assertion of integrability across the singular locus.

## Cancellation far out on the orbit

Fix $Z\in R$. The key point in `phase_at_infinity` is the order of the choices.
There is a neighborhood $U$ of $Z$ such that for **each** identity neighborhood
$V$ in $G(F)$ there is a compact $C\subseteq\mathfrak g(F)$ with the following
property. For every $Q=gX$ outside $C$ we can find $h\in V$ and $c\ne 1$ such that
$$
  \psi(B(hY-Y,Q))=c\qquad(Y\in U).
$$
Both $h$ and $c$ may depend on $Q$.

Choose linear coordinates and a scalar $a$ with $\lVert a\rVert>1$. Take the
compact shell $S$ on which the coordinate norm lies in
$[1/\lVert a\rVert,1]$. Given any punctured neighborhood of zero in $F$,
every $Q$ outside a sufficiently large compact set can be rescaled into $S$
by some $s$ in that neighborhood. Indeed the rescaling in `exists_shell`
has $\lVert sQ\rVert<1$, hence $\lVert s\rVert<1/\lVert Q\rVert$.

Consider a possible direction $v\in S$ for $sQ$ as $s$ tends to zero.

* If $[Z,v]=0$, then $v$ belongs to the Cartan of $Z$. Choose a representation
  with injective differential. The characteristic polynomial of its differential
  at $v$ differs from the one at zero by
  [`CartanProper.eq_zero_of_coeff`](CartanProper.md), since $v\ne0$.
  At $sQ$ its coefficients agree with those at $sX$ by conjugation invariance,
  and these tend to the coefficients at zero. Separating the two coefficient
  vectors excludes a whole neighborhood of $v$ for all sufficiently small $s$
  (`cartan_direction`).
* If $[Z,v]\ne0$, nondegeneracy and
  [`OrbitMeasuresProof.form_skew`](OrbitMeasuresProof.md) give a $w$ with
  $B([w,Z],v)=B(w,[Z,v])\ne0$. Scaling $w$ makes
  $c=\psi(B([w,Z],v))\ne1$ (`nontrivial_phase`). For small $s$ take
  $h(s)=\exp(sw)$. Then $h(s)\to1$ and
  $s^{-1}(h(s)Y-Y)\to[w,Z]$ jointly as $s\to0$, $s\ne0$, and $Y\to Z$.
  In `exists_motion` we first choose a nonzero $b$ with $bw$ in the
  [exponential chart](AmbientExponentialProof.md) supplied by
  `AmbientExponentialProof.exists_chart`. We apply `OrbitMeasuresProof.matrix_slope` to $bw$ at parameter
  $s/b$ and divide that slope by $b$. Multiplying the resulting matrix by
  the coordinates of the variable $Y$ gives the joint limit.
  The character of the pairing is locally constant, so
  $$
    \psi\bigl(B(s^{-1}(h(s)Y-Y),sQ)\bigr)=c
  $$
  for $sQ$ near $v$, $Y$ near $Z$, and all sufficiently small nonzero $s$.
  Bilinearity cancels the two scalars. We may then shrink the range of $s$
  to ensure $h(s)\in V$.

Compact induction on $S$ in `uniform_phase` intersects the finitely many test
neighborhoods. For a given $V$ it also intersects the corresponding punctured
neighborhoods of zero. Applying the shell property proves the claim.

## Averaging and local constants

Choose a compact open subgroup $K$ and a neighborhood $W$ of $Z$ with
$KW\subseteq U$. Use $V=K$ above, and give $K$ its probability Haar measure.
For $f$ supported in $W$ and $Q=gX$ outside $C$, write
$$
  H(k)=\widehat f(k^{-1}Q)
      =\int\psi(B(kY,Q)) f(Y)\,dY .
$$
The phase identity at $kY$ implies $H(hk)=cH(k)$. Thus left invariance forces
the average of $H$ to vanish (`average_zero_of_phase`). On the compact set
$K^{-1}C$ we can shrink $W$ so that $\psi(B(Y,Q'))=\psi(B(Z,Q'))$
for all $Y\in W$ and $Q'\in K^{-1}C$ simultaneously. If $\int f=0$ then
$\widehat f$ vanishes throughout this compact set. The average therefore
vanishes everywhere on the orbit.

`J_zero_of_average_zero` integrates this identity over $T_X(F)\backslash G(F)$,
where the orbit map sends $T_X(F)g$ to $g^{-1}X$. Each translate amounts to
right translation by $k$ on the quotient. By [orbital convergence](OrbitalConvergence.md)
and right invariance, the integral of the absolute value is finite and independent
of $k$. Continuity of the integrand and this bound justify Fubini. Integrating
first on the quotient gives the original orbital integral, which is consequently
zero. Multiplication by the discriminant factor preserves the equality.
This proves `vanishes_locally`.

On such a $W$ choose a compact clopen neighborhood inside $W$ and normalize
its indicator to a test $a$ of integral one. Applying the vanishing result to
$f-(\int f)a$ gives $D(f)=(\int f)D(a)$. A normalized test inside an overlap
shows that the constants on the two open neighborhoods agree. Since $R$ is
open, we take the neighborhoods inside $R$ and obtain a locally constant
function there. Extend it by zero. In `glue_values` a finite disjoint compact
open refinement of the cover of $\operatorname{supp} f$ splits each test
supported in $R$ into a sum of tests on which the local formula applies.

Finally, $R$ is invariant. The lemma `invariant_values` compares local
constants using translated tests. For $Z\in R$ choose a normalized test near $Z$
whose translate $Y\mapsto f(g^{-1}Y)$ is supported in a neighborhood carrying
the local formula at $gZ$. Adjoint invariance of the self-dual measure preserves
the normalization. The Fourier transform commutes with translation by the
adjoint action, and `J_translate` uses right invariance on the same quotient
as above. The two tests therefore have the same value under $D$, giving
$\theta(gZ)=\theta(Z)$. Off $R$ both values are zero. Only the quotient
measure at the fixed $X$ enters this proof.

The [proof by compact representatives](OrbitRegularDensityProof.md) glues local densities using uniqueness at each regular point.
