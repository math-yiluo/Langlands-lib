# A stable family of compact tests for twisted descent

`TwistedFiltrationStatement` gives a joint criterion for the compact test
hypotheses of `TwistedNormStatement`. It combines the two tests in
`WhittakerPushStatement` with `CompactStabilityStatement` on the ambient
group and `TwistedIsolationStatement` on the fixed side. This is a derived
form of the comparison of compact tests in Varma, *On descent and the
generic packet conjecture*, §5, especially Lemmas 5.14, 5.28 and 5.29.

## Charts and measures

Keep the split chart setting of `WhittakerPushStatement` over a
characteristic zero nonarchimedean local field $F$. In particular the two
charts $e,f$ have coordinate spaces $(X\times Y)\times T$ and $T$. Near
zero the involution negates the first two coordinates, and $\iota f$ is
the restriction of $e$ to $T$. Assume the twisted push and fiber identities
for $P$, `ChartAddition` for $e$, the two norm bounds for $\rho(e(v))-1$,
and the compact open lattices, neighborhood $W$, closed factors $U,Q$,
locally constant character $\chi$ and equivariance conditions of that
statement. Take $G$ totally disconnected, both Haar measures right invariant,
$\iota$ continuous, $V$ open and invariant by conjugation with $f$ taking
its source into $V$, and an ambient test $u$ of integral one.

Write $L=(A\times B)\times Z$, $D(p,y)=(2p,y)$ and $t_n\in F^\times$
with $t_n\to0$. Use the moving space dimension difference $d$ and put

$$\dim Y=\dim X+d,\qquad m=|2|_F,\qquad
\delta=m^{\dim(X\times Y)},\qquad r=\sqrt{m^d}/\sqrt\delta.$$

## Filtration and orbit hypotheses

Each element of $U$ eventually belongs to the open subgroups $K_n$.
For every open subgroup $J$ of $G$, eventually $Q\cap K_n\subset J$.
At all sufficiently large levels require the following conditions.

* The intersections of $K_n$ with $U$ increase and those with $Q$ decrease
  from $n$ to $n+1$.
* Use the paired `WhittakerCoordinates` of `WhittakerPushStatement` for
  $K_n$ and $K'$ on $t_nD(L)$ and $Z_n=t_nZ$. This includes the fixed
  conjugator $a$ for the involution, the conductor on $t_n^2 W$, the
  two axis conditions, compatibility of the fixed factors and character,
  and an additive map $q$ preserving $t_nD(L)$, killing $R$ and fixing
  coordinates in $t_n L$ that map into $U$ under $\mathrm{Ad}(a)e$.
  Require every element of $U\cap K_{n+1}$ to have the form
  $\mathrm{Ad}(a)e(v)$ for $v\in M$ with $qv=v$.
* For a symmetric nondegenerate pairing $\beta$ on $T$, additive character
  $\psi$ and point $z$, use `inversePhase` with center $-t_n^{-2}z$ on the
  fixed side. Require $\nu(K')=dT(Z_n)$ for the chosen additive Haar measure.

For the germ data $\Gamma$, assume square homogeneity in the indicated
regular and lower dimensions. The point $z$ misses every lower support and
every regular support except possibly the selected one $r_0$. Assume
`OrbitPatch` for the selected distribution on $z+t_nZ^\perp$, where the
annihilator uses $\psi,\beta$ and the radii are `dilationRadius` of $t_n$.

## Conclusion

One family $C$ of compact types has underlying groups $K_n$ eventually,
approximates $(U,\chi)$, is stable and is eventually invariant under
$\theta$. The scalar $r$ is positive. With Fourier transform given by
$\psi,\beta,dT$ and lift `tensorLift f P u`, the same family satisfies
`IsolatesCompact` with orbit $r_0$ and scalar $r$. This criterion does
not construct the charts, the paired coordinates or the orbit patch, and
assumes no character expansion for a representation.
