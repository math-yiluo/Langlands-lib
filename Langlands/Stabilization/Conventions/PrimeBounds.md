# The numerical exclusions at a finite place

`Langlands.Stabilization.Conventions.PrimeBoundsStatement` states the
comparison of the two prime bounds of Mœglin and Waldspurger and the
minimal enlargement of a finite set for the numerical conditions.

## Which degree enters the bound

Take a number field $k$, a finite place $v$, its residue characteristic
$p$ and the completion $k_v$. Write $e$ for the ramification index of
$k_v/\mathbf Q_p$, $f$ for its residue degree, and $D=[k_v:\mathbf Q_p]=ef$.
These are `ramificationIndex` and `residueDegree` of
`Langlands.Global.CompletionPadic.topologicalData v`, and
`Langlands.Endoscopy.Weighted.completionDegree v`, respectively.
For absolute rank $r$ and dimension $d$ put
\[
 \psi(r)=\max\{m\ge 1:\varphi(m)\le r\},\qquad N=\max(\psi(r),d).
\]
`waldspurgerPsi` takes the supremum in the natural numbers. The first
assertion says that this is indeed a maximum for $r>0$ and equals zero
at $r=0$. The latter extends the positive-rank definition in Waldspurger
§4.3, as in `Langlands.Endoscopy.Weighted.Unramified.ExponentialBound`.
`waldspurgerN` uses this $\psi$.

* `mwLocalHyp` is $Ne+1<p$ in I.6.1 (Hyp), p. 157, an extra local
  hypothesis. The authors do not impose it throughout I.6.
* `mwLargePrime` is $5<p$ and $ND+1<p$ in VI.1.1, p. 592 and
  VII.2.1, p. 774. The latter section uses this bound in the complement
  to the weighted fundamental lemma.

The second assertion expands the global bound into $5<p$, $dD+1<p$ and
$mD+1<p$ for every positive $m$ with $\varphi(m)\le r$. This is the
form of the two size tests in `Langlands.Endoscopy.Weighted.WaldspurgerBound`
with the full degree in place of the ramification index. It also gives
`mwLargePrime → mwLocalHyp` and identifies the exact difference as
\[
 Ne+1<p\le\max(5,Nef+1).
\]

## Least enlargement

VI.1.10, pp. 604–605, adds condition (3) for the finite set $B$ of
values of the functions $B_\Omega$ on their root systems. Each must be
prime to $p$, i.e. a unit of the completed integers (`IsScaleUnit`).
For this clause only the values matter. The statement allows any finite
set of nonzero rationals, including the empty set for VI.1.1 alone.
`mwNumericalExceptions` consists of the places failing the global bound
or one of these unit tests. The final assertion says that adjoining this
set to any finite set $S$ of finite places gives the least finite superset
of $S$ satisfying all these conditions off it. For finiteness one can
use `Langlands.Endoscopy.Weighted.uniformFiniteException` with the singleton
$\{N\}$. Its uniform cutoff can exclude more places than the exact tests.

These consequences of the printed formulas apply to the numerical part
of the exceptional set. Ramification of groups or characters, existence
of a twisted hyperspecial space and the archimedean places are separate
conditions. No local transfer identity follows just from the inequalities.

## Sources

* J.-L. Waldspurger, *L’endoscopie tordue n’est pas si tordue, intégrales
  orbitales*, manuscript of 15 May 2006, §4.3, definitions immediately
  before (3) and (3), printed p. 48,
  `waldspurger-endoscopie-tordue-2006-manuscript`, SHA-256
  `5d4b25c8b67140aad537efaba3fe509b842ea381c4c9d428f63560ac68a3daae`.
* C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des
  traces tordue*, vol. 1 (2016), I.6.1 (Hyp), printed p. 157,
  `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* Same work, vol. 2 (2016), VI.1.1, printed p. 592, VI.1.10 (1)–(3),
  printed pp. 604–605, and VII.2.1, printed p. 774,
  `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
  `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
