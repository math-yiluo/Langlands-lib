# Transport of the rational unitary identity

`Langlands.Stabilization.Descent.unitaryTransport` proves
`UnitaryTransportStatement` by calculations in the coordinates of
[`UnitaryChart`](UnitaryChart.md). The matrix identities hold for every
$a\in\overline{\mathbb Q}$ with $a^4=-1$. The assertions about geometric
points and descent hold for each supplied `UnitaryOrbit.Chart`. Existence
of such a chart is a separate statement.

## The basis and the endpoint

The relation $a^4=-1$ gives $a\ne0$. Put $i=a^2$, so $i^2=-1$.
The determinant of $J=dS$ is one by the diagonal product for $d$ and
cofactor expansion for the reversal matrix $S$. It follows that
$R(a)J=aP$, whence $\det R(a)=a^4\det P=1$. Also $dJ=S$ since $d^2=1$.

`det_g` expands the determinant along successive first rows and clears
denominators. The two nonzero first-row entries $1,i$ each contribute
$i/(2a^2)$, giving $\det g(a)=i/a^2=1$. For `gram_g` the proof computes
all entries of $g(a)(aP)g(a)^t$. Rows one and four are supported on the
first two coordinates, rows two and three on the last two. All four rows
have norm zero for this bilinear form, by $1+i^2=0$ on the first block
and $1-1=0$ on the second. Their two within-block pairings are
$a(1-i^2)/(2a)=1$ and $a(1+1)/(2a)=1$, giving precisely $S$.

For a chart $C$, write $a=C.a$, $r=C.D.\mathrm{origin}$ and $R=R(a)=m(r)$.
The group isomorphism in the chart transports the matrix coordinates
$\rho$ to $m$. Thus `m_injective`, `det_m` and `m_onto` follow from the
corresponding properties of $\rho$. Write $\theta_J$ for the geometric
twist on the quasi-split group. By `pinned`,
$m(\theta_J(x))Jm(x)^t=J$. In `m_conj_mul_J` this gives
\[
 m(xy\theta_J(x)^{-1})J=m(x)\,(m(y)J)\,m(x)^t.
\]
The left side uses `conj` with argument $x^{-1}$ in the Library's right
action convention. The rational identity maps to $r$, so for every lift
$m(x)=g(a)$ the formula gives $m(q(x))J=S=dJ$. Cancelling $J$ proves
`m_q_of_m_eq_g`. Surjectivity onto determinant-one matrices supplies
such an $x$ in `lift_g`.

## Removing the cochain

Let $\sigma X$ denote entrywise application of $\sigma$ to a matrix.
For a geometric point $t$ of the quasi-split group set $X=m(t)$,
$Y=m(\sigma\cdot t)$ and $U=m(u_\sigma)$. Write $V$ for the matrix
obtained by transporting $t$ back to the original group and applying
its Galois action. The equation `group_descent` gives $VU=UY$.

If $\sigma(i)=i$, then $U=1$ and `action` gives $Y=V=\sigma X$.
Otherwise $U=R$ and $VP(\sigma X)^t=P$. Therefore
\[
 RYJ(\sigma X)^t=VRJ(\sigma X)^t=aVP(\sigma X)^t=aP=RJ.
\]
Cancelling $R$ proves the outer branch $YJ(\sigma X)^t=J$ of `m_smul`.

## The scalar before taking coinvariants

Set $Z=m(z_\sigma)$ and $B=m(\sigma\cdot r)$. The equation
`space_descent` at the identity has $z_\sigma^{-1}$ on the left of
the twisted conjugate. Moving this factor across and applying
`m_conj_mul_J` gives the equation of `origin_descent`,
\[
 Z(RJ)=U(BJ)U^t.
\]
Since $P$ and $J$ are fixed entrywise, $\sigma R=R(\sigma a)$.
Also $(b/a)R(a)=R(b)$, as is seen by multiplying by $J$.

* If $\sigma(i)=i$, then $U=1$ and $B=\sigma R=(\sigma a/a)R$.
  The right side is $(\sigma a/a)RJ$.
* Otherwise $U=R$ and `m_smul` at $r$ gives $BJ(\sigma R)^t=J$.
  Substituting $R^t=(a/\sigma a)(\sigma R)^t$ on the right gives
  $(a/\sigma a)RJ$.

Right cancellation of $RJ$ gives `m_z` with the indicated scalar
`shift` in each case. Finally $(\sigma(i))^2=i^2=-1$, so $\sigma(i)$
is either $i$ or $-i$. Squaring the respective ratios gives $1$ or
$-1$, proving `shift_sq`.
