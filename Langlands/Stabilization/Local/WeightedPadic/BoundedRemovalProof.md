# Cancelling all unitary zeros of a factored denominator

`boundedRemoval` proves `BoundedRemovalStatement`. It uses `Wall.divide_phase` to remove a linear factor from the numerator and denominator together.

Keep an arbitrary continuous multiplier $r$ representing the rest of the denominator. Say a scalar factor $d$ is removable for $f$ on $S$ if it is continuous and, given a Laurent numerator $p=drf$ on $S$, one can replace $d$ by a nowhere vanishing Laurent factor and $p$ by another Laurent numerator in the same identity. A nowhere vanishing Laurent factor already has this property. It passes to products by removing each factor in turn while keeping the other in $r$.

For the binomial $d(t)=\chi_g(t)-\chi_g(a)$, suppose $d$ is nonzero at some point of the torus. With $C$ a bound on $f$, the inequality

$$
\|p(t)\|\leq \lvert d(t)r(t)\rvert C
$$

holds on $S$ and extends to the whole torus by continuity and density. In particular $p$ vanishes on the full level set of $\chi_g(a)$. For a generator $g$ of the lattice on the line, `Wall.divide_phase` gives a Laurent quotient. Cancelling at points of $S$ where $d$ is nonzero identifies that quotient with $rf$. The nonvanishing set of $d$ is open and dense by Laurent uniqueness, so its intersection with $S$ is dense. Relative continuity extends the quotient identity to every point of $S$. This removes $d$ with replacement factor $1$.

For each line use `Wall.generator` and `Wall.polynomial_of_line` to write the factor as a monomial times a polynomial in the phase of the generator. Keep a point of nonvanishing throughout. When there is a zero on the torus, divide the polynomial by the corresponding linear factor, remove that binomial as above and apply induction on degree. The quotient stays nonzero at the chosen point. This also covers repeated roots. The monomial is nowhere zero. Finally combine the factors over the finite index set and take $r=1$ to get `PoleFreeOn`.
