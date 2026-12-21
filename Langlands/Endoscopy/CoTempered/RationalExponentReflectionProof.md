# Proof of reflection of supercuspidal Jacquet exponents

`rationalExponentReflection` proves `RationalExponentReflectionStatement`.
The conclusion is the occurrence implication used in the proof of
Lemma 7.2.3 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), p. 125,
where it follows from Lemma C.2.3, pp. 168–169. The proof here uses
rational Jacquet compatibility and one term of the Levi alternating sum.

## The observed factor and its transport

Start with a maximal proper parabolic $P$ and an irreducible product
constituent $\rho\boxtimes\sigma$ of its normalized Jacquet module on
$\pi$, with $\rho\simeq\rho_0\otimes|\det|_E^s$ and $\rho_0$ irreducible,
unitarizable and supercuspidal. By `occurs_standard_iff`, `standard_product`
gives the corresponding irreducible subquotient $Y$ of $r_J\pi$ in the
standard Levi coordinates of the realization. It is smooth by
`smooth_subquotient`.

Use `Opposition` at $P$ to choose the lift of the longest representative,
the associated subset $J'$, and the maximal proper parabolic $Q$ with
the indicated rational coordinates at $J'$ and the same GL size. Let
$t:M_J\to M_{J'}$ be the resulting transport. The action specified on
the GL inclusion by $t^{-1}$ is, up to inner conjugation,
$a(g)={}^t c(g)^{-1}$ with $c$ acting entrywise. By `glReflection`,
$$
\tau=a^*\rho\simeq \rho^\vee\circ c,\qquad
\tau\simeq (a^*\rho_0)\otimes|\det|_E^{-s}.
$$
Both $\tau$ and $a^*\rho_0$ are irreducible supercuspidal and $a^*\rho_0$
is unitarizable. The proof uses the pullbacks themselves as witnesses.

## From an alternating sum to the opposite Jacquet module

By `jacquet_class`, $[r_J\pi]$ is a sign times the pullback along $t$ of
the Levi alternating operator applied to $[r_{J'}\pi']$. The multiplicity
of $Y$ in the actual object $r_J\pi$ is positive. Thus `levi_detect_term`
gives an irreducible admissible constituent $X$ of $r_{J'}\pi'$ and a
subset $S$ of $J'$ such that $(t^{-1})^*Y$ occurs in the admissible
term $i_S r_S X$. By `transported_first`, the restriction of this term to
the distinguished GL factor has $\tau$ as a subquotient.

In `recover_product`, the second group in the coordinates at $J'$ inherits
its topological properties by `second_topology`. The radical of the inner
parabolic is a limit of compact subgroups, so the conjugation modulus is
trivial on that radical. The `StandardBlocks` hypothesis supplies the
block condition for $S$. Applying `cuspidalTerm` now gives an equivalence
of $X$ with the product of $\tau$ and some residual representation
$\sigma'$ in these coordinates. Transporting irreducibility and the
subquotient along this equivalence gives an actual irreducible product
constituent of $r_{J'}\pi'$.

Finally `realize_twist` substitutes the equalities of the standard index
and GL size and uses `occurs_standard_iff` in the reverse direction for
$Q$. The resulting occurrence at $-s$ supplies `AubertExponentReflection`.
The argument allows both the parabolic and the residual factor to change.
