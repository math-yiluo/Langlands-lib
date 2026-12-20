# Regularity of the upper CM character

At a complex place $v$ of a CM field, `complexComponent` transports the
infinite component of a Hecke character to $\mathbf C^\times$ through
the chosen embedding of the completion. The inverse isometry guarantees
continuity. For a character with the data `Realized m B χ` of
`ProductCMCharacter`, `Realized.component` gives

$$
  \chi_v(z)=(z/\bar z)^{m(v)}=(z/|z|)^{2m(v)}.
$$

For the first equality use `HarrisDatum.single` and the formulas for its
complex coordinates, leaving only the chosen factor of `angular`. The
second is `component_matrix`, using $z\bar z=|z|^2$. In particular the
component is trivial on $-1$ and conjugation inverts it.

## Distinctness from the conjugate

If $m(v)>0$ and $n>0$, choose a complex number with $z^{m(v)n}=i$.
Then the $n$th power of the component at $z$ is $i/\bar i=-1$.
Thus no positive power of the component is trivial. Evaluation on the
corresponding local inclusion gives the same conclusion for the global
character. Conjugation invariance would make the character equal to its
inverse by `Realized.conjugate`, contradicting the case $n=2$.

For an orthogonal row, the initial and base weights are even by the two
discreteness hypotheses of `Problem`. Thus `twice_exponents` recovers
the initial weight over the distinguished place and the scaled weight
over every other place. The initial weight is positive, so
`Realized.regular` gives distinctness for every scale. This verifies a
character condition used in quadratic induction without asserting any
automorphic induction theorem.
