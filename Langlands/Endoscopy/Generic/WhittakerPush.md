# Twisted descent from compatible Whittaker coordinates

`WhittakerPushStatement` combines `WhittakerLevelStatement` and
`ChartPushStatement` using `Tempered.WhittakerCoordinates` on the ambient
and fixed groups. It addresses the comparison of compact tests in Varma,
*On descent and the generic packet conjecture*, Remarks 5.25–5.26 and
Lemma 5.28, pp. 141–143. The two tests and their characters are constructed
from coordinate data. The common phase on the fixed group and the
intertwiner test in the ambient group are retained for use in
`TwistedIsolationStatement` and `CompactStabilityStatement`.

Use the groups $G,H$, measures, twisted push and fiber identities,
compatible charts $e,f$ on $E=(X\times Y)\times T$ and $T$, continuous
involution $\theta$ and fixed injection $\iota$ of `ChartPushStatement`.
Keep its compact open additive subgroups $A,B,Z$, $L=(A\times B)\times Z$,
$D(p,z)=(2p,z)$, and nonzero scalars $t_n\to0$. Put

$$m=|2|_F,\quad \delta=m^{\dim(X\times Y)},\quad
r=\frac{\sqrt{m^d}}{\sqrt\delta},\quad \dim Y=\dim X+d,$$

using additive Haar scaling. Assume the map $\rho$ of `ChartPushStatement`
satisfies both $\|\rho(e(v))-1\|=O(\|v\|)$ and the reverse bound at zero.
Fix a neighborhood $W$ of zero in $E$. The subgroups $U,Q$ are closed,
the character $\chi$ of $U$ is locally constant, and $\theta$ preserves
both subgroups and the character.

For all sufficiently large $n$, set $B_n=t_nD(L)$ and $Z_n=t_n Z$.
Allow the following data to depend on $n$.

* Let $a$ be fixed by $\theta$ and $x=\mathrm{Ad}(a)$. Use ambient
  `WhittakerCoordinates` for $U,\chi,Q$, compact open group $K$,
  conjugator $a$, chart $e$, lattice $B_n$, larger subgroup $M$,
  radical subgroup $R$, error subgroup $I$, bracket $b$ and additive
  character $\alpha$. Require $\alpha$ to be trivial on $t_n^2 W$.
* The scaled $A,B$ axes map under $x\circ e$ into $U,Q$, respectively.
  An additive map $q:E\to E$ preserves $B_n$, kills $R$ and fixes each
  $v\in t_n L$ with $x(e(v))\in U$.
* Use fixed-group `WhittakerCoordinates` for closed $U',Q'$ and locally
  constant $\chi'$ on $U'$, compact open group $K'$, conjugator $1$,
  chart $f$, lattice $Z_n$ and corresponding data $M',R',I',b',\alpha'$.
  The map $x\circ\iota$ sends $U',Q'$ into $U,Q$ respectively, with
  $\chi$ pulling back to $\chi'$ on $U'$.

Then there are compact types $C,c$ with groups $K,K'$. The ambient type
is factored along $U,Q$ with character $\chi$ and invariant under
$\theta$. For $v\in M$ fixed by $q$, if $x(e(v))$ intertwines $C$ then
$x(e(v))\in K$. On $Z_n$ the test $c.f$ has `CommonPhase` with
$\nu(K')^{-1}\alpha'$. Finally $r>0$ and some Schwartz–Bruhat test $v$
on $G$ satisfies

$$r\int_G v\,d\mu=1,\qquad P(v,c.f)(y)=C.f(ay\theta(a)^{-1}).$$

The two coordinate hypotheses include the subgroup factorizations,
annihilator identities, bracket estimates and deep phase comparisons.
The statement concerns individual large levels. It does not assert
nesting across levels or the orbital patch needed for isolation.
