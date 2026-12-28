# A common convergence chamber for the two GL entries

This establishes the simultaneous integral realization needed for
reflected adjunction in the nonarchimedean GL steps of AGIKMS v3,
Theorem 1.8.1, Proposition 2.1.7 and §§2.3–2.4. The inducing blocks are
irreducible tempered representations. The two rational presentations
use the same additive character and self-dual measure.

`Lift.changeCarrier` transports a Weyl integral across an equivalence
of inducing representations. On a smooth dual test, mapping the
integral by the inverse equivalence recovers the original carrier.
`BlockLine.Operators.direct` and `opposite` evaluate the unnormalized
rational presentations and return both to the same Levi. The latter
uses the tensor equivalence from `BlockModels.reindex` and retains the
two signed translations of `BlockModels.reverseEntry`.

Given a forward parameter $s$, the reverse parameter at index $i$ is
$-\overline{s_{w^{-1}i}}$. An inversion $(i,j)$ of $w^{-1}$ corresponds
to $(w^{-1}j,w^{-1}i)$ of $w$, with the same real exponent difference.
Hence the maximum of the two chamber bounds suffices.
`paired_in_chamber` applies both defining integral formulas there and
uses `BlockModels.pairedWeyl` to obtain `PairedIntegrals`.

On a real direction $d$ positive on the inversions, this reflection
sends $zd$ to the permuted parameter of $(-\bar z)d$.
`paired_on_line` gives the result throughout a punctured neighborhood
inside the common chamber. `exists_paired` uses
`Operators.exists_of_tempered` twice, including for the permuted
blocks, to choose both presentations with nonzero normalized values
at zero. It gives the punctured neighborhood for every such direction.
The assertion about integral realizations concerns the unnormalized
families away from the origin. No Whittaker coefficient identity is
assumed in this argument.
