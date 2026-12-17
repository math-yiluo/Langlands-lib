# Twisted regular coefficient from compact approximation

`Langlands.Endoscopy.Outer.RodierCoefficientStatement` determines the
regular coefficient in a local expansion at an involution. It separates
the trace calculation from the analytic construction of the compact
approximation. In particular the coefficient in `Chart.LocalExpansion`
is an arbitrary complex number, possibly zero.

## Compact approximation

Let $L$ be a local group with a two-sided Haar measure $dg$ and
$\epsilon^2=1$. Suppose conjugation by $\epsilon$ preserves the subgroup
$U$ and its character $\chi$. Let $\pi$ be the model of an admissible
irreducible class. A `RodierSequence` gives compact open subgroups
$K_n\subset L^\circ$ and characters $\eta_n$ preserved by $\epsilon$.
The test $e_n$ called `projector` is supported on $K_n$ and equals
$\eta_n^{-1}/\operatorname{vol}_{dg}(K_n)$ there. The twisted test is
$$
 f_n(g)=e_n(\epsilon^{-1}g).
$$
Write $W_n$ for the $(K_n,\eta_n)$-eigenspace in $\pi$. The hypothesis
`Stabilizes` says that for all sufficiently large $n$ the map
$$
 \operatorname{Hom}_U(\pi,\chi)\longrightarrow W_n^*,\qquad
 \ell\longmapsto\bigl(v\mapsto\ell(\pi(t_n)v)\bigr)
$$
is bijective, for elements $t_n$ commuting with $\epsilon$. In the
regular nilpotent setting $t_n$ corresponds to the inverse powers of the
element used to conjugate the compact subgroups. This hypothesis is
about vector spaces and a particular restriction map. It specifies
neither a character value nor a sign.

## Expansion and descent

Take a chart $D$ on a space $X$ with origin, a distinguished nilpotent
integral $\mu$ and other integrals $\mu_j$. Write $J$ for its Jacobian.
Assume there are coefficients $c,a_j$ and a neighborhood of zero such
that for every Schwartz–Bruhat test $h$ supported in the neighborhood,
$$
 J\Theta_\pi(D.\mathrm{lift}(h)) =
 c\mu(\widehat h)+\sum_j a_j\mu_j(\widehat h).
$$
`Compatible` requires the contractions of any fixed test and the
sequence of Lie tests $h_n$ supplied by the approximation to be
eventually supported in each neighborhood of zero. For large $n$,
$$
 \mu(\widehat h_n)=1,\qquad \mu_j(\widehat h_n)=0,\qquad
 T(f_n)=T(D.\mathrm{lift}(h_n))
$$
for every $j$ and every conjugation-invariant distribution $T$.
The last identity uses the normalization of the lift, before multiplying
by $J$ in the expansion. The varying tests $h_n$ explain why a uniform
local expansion is required here. An expansion along contractions of
each fixed test alone does not supply that uniformity.

## Trace calculation and conclusions

Left translation by $k\in K_n$ multiplies $e_n$ by $\eta_n(k)$.
Consequently $\pi(e_n)$ has image in $W_n$. Integrating against an
eigenvector cancels the character and the volume, so this operator
restricts to the identity there. Its image is finite dimensional by
admissibility. Since $\epsilon$ preserves the compact character,
$\pi(f_n)=\pi(\epsilon)\pi(e_n)$ has image in $W_n$ and restricts there
to $\pi(\epsilon)$. The full trace therefore equals the trace of this
restriction. On dualizing, the restriction map above intertwines its
transpose with pullback by $\pi(\epsilon)$ because $t_n$ commutes with
$\epsilon$. Transposition and conjugation preserve trace. Thus eventually
$$
 \Theta_\pi(f_n)=\operatorname{tr}
 \bigl(\ell\mapsto\ell\circ\pi(\epsilon)\mid
       \operatorname{Hom}_U(\pi,\chi)\bigr).
$$
This also works when the space is zero. The character distribution is
conjugation invariant for the two-sided Haar measure. Apply descent to
this distribution and the expansion to $h_n$ to obtain $c$ equal to
$J$ times the displayed trace. Applying the same expansion to the
contractions of any fixed test gives `Chart.Expands` for the singleton
family with this coefficient.

## Origin and scope

S. Varma, *On descent and the generic packet conjecture*, Forum Math.
29 (2017), `varma-descent-generic-packet-2017-pdf`, SHA-256
`e906413801aee07fff242bd82c757bdd4cfa6741a8190dffd219db63d289199a`,
Proposition 4.8 and Corollary 4.10 p. 128, (4.4) p. 129, §5.1.6
pp. 137–138, Lemma 5.14 p. 138, Remark 5.24 p. 141, Lemmas 5.28–5.29
pp. 141–143, Theorem 5.30 and Remark 5.33 pp. 143–144. These motivate
the compact approximation, descent and normalizations. The criterion
uses the dual of the approximation map in regular degree, with trivial
twisting character on the connected group. It assumes eventual
bijectivity and isolation of the distinguished Fourier integral,
including for a representation with zero Whittaker space. Existence
of such data for a specified involution is a separate question.
