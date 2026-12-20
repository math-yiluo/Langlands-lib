# The diagonal correction and the pairing of a non-tempered head

`Langlands.Endoscopy.CoTempered.mixedHead` proves [MixedHeadStatement](MixedHead.md).
It extracts the integral transfer identity and the pairing of each Langlands
quotient from the same comparison of characters.

The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*, §7.6, pp. 132–133
for the quotient pairing and pp. 133–134 for the transfer in the proof of
Lemma 7.6.1 (`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The Lean statement assumes the standard module data in `Family` and the
comparison on matching tests in `Comparison`, including its extension to
all component representatives. The proof concerns this conditional step
of the argument.

## From matching tests to formal characters

Write $I_i$ for the standard module attached to occurrence $i$ at $x$,
$Q_i$ for its head, $\pi_k$ for a label at $y$, and $\delta_l$ for a label
at $z$ transported to the group of $y$ by `identify`. Write $e$ for `erase`
and $c$ for `correct`. All sums count occurrences.

Fix a representative $s$ at $y$. For a test supported as required at $s$,
`Comparison.matchTests` gives a finite decomposition at the level of
irreducible character evaluations. In `supported`, apply ECR2 to each
matching pair at $s+s_y$, where $s_y$ is the Arthur element. The component
index in the comparison cancels the inverse index of the distribution.
Its second Arthur shift gives $s+s_y+s_y=s$ by `Spectrum.distribution_shift`.
Interchanging the two finite sums then restores each character evaluation
on the original test.

For the full even orthogonal group, `all_tests` splits an arbitrary test
into the component of determinant $\det(s)$ and its complement. On the
complement `PacketAction.vanish` applies to each of the three sums. The two
comparisons supply commutation with determinant twisting for the standard
and diagonal terms, and the mixed packet uses `commutes_single`. The
hypotheses on $e$ and $c$ ensure the same component is complementary for
all three terms. For the other groups the support condition is automatic.

By independence at $y$, `Spectrum.realize_injective` now gives `formal`,
an equality of finitely supported functions on admissible irreducibles
$$
\sum_i \langle e(s),i\rangle_x [I_i]
= \sum_k \langle s,k\rangle_y [\pi_k]
  + \sum_l \langle c(s),l\rangle_z [\delta_l].
$$

## Specialization at zero

Since $e$ is additive, at zero the standard and mixed weights all equal one.
The diagonal weights are signs by `Paired` at $z$. The hypothesis `at_zero`
identifies their argument with `correctionElement`, the sum of the generators
of lengths $n$ and $n+2$, omitting the first when $n=0$. In `integral` choose
an integer lift $\epsilon_l\in\{1,-1\}$ of each of these weights. Push the
identity forward along the map forgetting the admissibility proof.
`Family.factors` identifies each resulting standard character with the complex
cast of the Jordan–Hölder multiplicities. Injectivity of $\mathbb Z\to\mathbb C$
at each coordinate yields
$$
\sum_i [I_i] = \sum_k [\pi_k] + \sum_l \epsilon_l [\delta_l]
$$
with integral coefficients on all irreducible classes.

## Coefficient at a head

For fixed $i$, `head_entry` computes the coefficient of $Q_i$ in $[I_j]$.
For $j=i$ this is one by `Family.once`. For $j\ne i$, distinctness excludes
$Q_i=Q_j$, and any remaining constituent would be tempered by `Family.other`,
contradicting `Family.positive`. Transport across the group equality preserves
temperedness, so the diagonal packet contributes zero at $Q_i$ as well.
Thus `head_sum` gives
$$
\sum_{k\, :\, \pi_k=Q_i} \langle s,k\rangle_y = \langle e(s),i\rangle_x .
$$
At zero the left side counts the fiber and the right side equals one.
`unique_fiber` selects its sole occurrence. For every $s$ the sum reduces to
that same occurrence's pairing, giving the required formula without a
multiplicity assumption on the rest of the mixed packet.
