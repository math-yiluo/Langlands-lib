# Proof of the simultaneous lifting of normalized restrictions

`restrictionImage` proves `RestrictionImageStatement` in its full universe
generality (parameters `u w z`, as in the statement).

**Source.** C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1 (2016), source ID
`moeglin-waldspurger-2016-twisted-stabilization-1`, PDF SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`. The
target is the lemma of II.3.1, printed p. 279: for $J\in\mathcal
J^{\tilde G}_{\tilde M}$, $\operatorname{Ann}^{\tilde G_J}_{\tilde M}
\subseteq\operatorname{Ann}^{\tilde G}_{\tilde M}$, proved there through
the inclusion of the image of $\operatorname{res}^{\tilde G}_{\tilde M}$ in
that of $\operatorname{res}^{\tilde G_J}_{\tilde M}$. The proof below
rebuilds that image comparison from the filtration of I.4.2, printed
pp. 76–79, and the simultaneous restriction of I.4.3, printed pp. 80–81.
In the notation of the statement, $X$ plays the role of $\tilde G$ and the
source `Z.X` of the local family that of $\tilde G_J$.

**Normalization.** As on p. 279 ("on fixe des mesures sur chaque groupe"),
Haar measures are fixed on every group, so restriction is the actual linear
map `SourceLevi.constant d` between orbital quotients, with the normalized
constant terms of `DescentLaws`. Evaluation of a quotient class at a regular
point is the normalized orbital integral of the Library's `Tests.eval`. A
row moved by rational conjugation by $g$ is multiplied by $\omega(g)^{-1}$
(`Source.eval_conj`, with `sqrtDiscriminant_conj` and `orbitalCharacter`).
A rational normalizer element $m$ of a Levi space acts on Schwartz–Bruhat
functions by $f\mapsto\omega(m)\,(f\circ\varphi_m)$, where $\varphi_m$ is
its map of the twisted Levi, and hence on the orbital quotient.

## Route

On p. 279 Mœglin and Waldspurger compare the two images through the
description of the image of restriction in I.4.3 by Weyl compatibilities
and the inclusion $W^{G_J}(\tilde M_0)\subseteq W^G(\tilde M_0)$. The Lean
statement replaces these group-theoretic inputs by the geometric criterion
in its hypotheses, and the proof constructs one simultaneous lift directly.
It follows the induction at the end of the proof of I.4.3, p. 81: the
degree of the grading `A.grading d` plays the part of $a_{\tilde M}$ in the
filtration of I.4.2, so further Levi spaces of a representative occur in
higher degree, and the restrictions are corrected from the highest degree
down. `Grading.lift` plays the part of the surjectivity in the lemma of
I.4.2, p. 76, onto Weyl-invariant cuspidal pieces.

## Three auxiliary lemmas

* `orbitalAnn_mono`: if $\operatorname{im} r\subseteq\operatorname{im} r'$,
  then a distribution $\delta$ killing every $r'(g)$ kills every $r(f)$,
  since $r(f)=r'(g)$ for some $g$. So
  $\operatorname{Ann}(r')\subseteq\operatorname{Ann}(r)$ in
  `geometricAt` for every filter on the Levi indices.
* `action`: two normalizer elements, for embeddings of the same Levi space
  into two sources, with the same character value and the same point map,
  have the same weighted pullback on Schwartz–Bruhat functions, hence act
  in the same way on the orbital quotient.
* `row`: if a regular point $q$ of one Levi embedding is the rational
  conjugate by $g$ of a regular point $s$ of another, then the row of the
  constant term at $q$ is $\omega(g)^{-1}$ times the row at $s$. This is
  `SourceLevi.eval` on both sides followed by `Source.eval_conj`.

## The simultaneous lift

Fix an ambient class $x$. `LeviTowers.bounded` gives $N$ with every degree
below $N$. For $n\le N$ let $T(n)$ assert a subsystem class $y$ whose
restriction at every selected $p$ of degree at least $n$ equals the
restriction of $x$ along $B_p$. $T(N)$ holds with $y=0$, vacuously, and
`Nat.decreasingInduction` reduces $T(0)$ to the step from $T(n+1)$ to
$T(n)$.

Given $y$ for $n+1$, put
$a_p=\operatorname{res}_{B_p}(x)-\operatorname{res}^{Z.X}_p(y)$. For $p$
of degree $n$, $a_p$ lies in the cuspidal piece `(A.grading d).cusp p`,
the joint kernel of the deeper constant terms intersected with the
invariants of the Weyl symmetries `A.weyl p`.

* *Deeper constant terms vanish.* For a further Levi $k$ of $p$ the
  hypothesis supplies a direct embedding $D$ nested with $B_p$. By
  `SourceRestriction.eq_of_eval` and the separation law of `DescentLaws`
  it suffices that the rows at all $D$-regular points $q$ vanish. By
  `SourceLevi.eval` such a row is the row of $a_p$ at the intermediate
  point. The hypothesis gives $r\in P$ of degree greater than $n$, a
  common regular point $s$ and conjugators $g,g'$ with
  $\omega(g)=\omega(g')$. By `row` in $X$ and in `Z.X`, the two rows of
  $a_p$ are $\omega(g)^{-1}$ times the rows at $s$ of the restrictions at
  $r$, and these agree by the induction hypothesis. So the difference is
  zero.
* *Weyl invariance.* An element $u$ of `A.weyl p` lies in the range of
  the weighted normalizer action of the subsystem, which by
  `weylAction_range` is the range of the chart representation; so $u$ is
  the action of the chart of a rational normalizer element $m$. The
  hypothesis gives $m'$ for $B_p$ with the same character value and the
  same twisted map, so by `action` the two actions agree. Each fixes its
  constant term by `Normalizer.constant`, so $u(a_p)=a_p$.

Extend the family by zero to the representatives of degree $n$ outside
$P$. `Grading.lift`, with the local extension property `SourceGerms`, the
zero-dimensional parameter space and finiteness of the representatives,
gives a subsystem class $v$ whose restrictions vanish in degrees above $n$
and equal the prescribed cuspidal pieces in degree $n$. Then $v+y$
satisfies $T(n)$: in degree $n$ its restriction is
$a_p+\operatorname{res}^{Z.X}_p(y)=\operatorname{res}_{B_p}(x)$, and above
$n$ it is that of $y$.

At $n=0$ this is the simultaneous lift, the first conjunct. Taking one
coordinate gives
$\operatorname{im}\operatorname{res}_{B_p}\subseteq
\operatorname{im}\operatorname{res}^{Z.X}_p$, and `orbitalAnn_mono`
turns this into the reverse inclusion of the annihilators on
`geometricAt` for every filter $L$ on the Levi indices.
