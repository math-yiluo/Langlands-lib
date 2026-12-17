# Proof of the two inducing character conditions

`kpRankTwoMatchedPrincipal` works with the full ordinary induction.
`principal_length` applies `AllFieldBZ.Classification.irreducibleProductFiniteLength`
to the two character lines. In `finiteLength_density` the distribution
character of a finite-length admissible representation is the sum of the
characters of its composition factors for every Haar measure. Summing the
locally integrable character functions from `characterLocalIntegrability`
gives a density $\theta$ representing this distribution. Local constancy
of the finitely many summands at regular semisimple matrices identifies
$\theta$ there with the local character values.

The proof isolates `exists_rankTwo_matched_star_ne_zero`. For any such
finite-length character with nonzero trace on the match, every representative
of the character values on regular power fibres has a star transform nonzero
at some regular power. The argument below proves this by contradiction.

Suppose an inducing character is nontrivial on $\mu_n(F)$. The zero value
satisfies `IsRankTwoPrincipalStarValue` at every regular power, by its split
and nonsplit clauses. By uniqueness, the star transform calculated by
`rankTwoLinearPrincipal_transform` vanishes there. Its denominator and
character lift constant are nonzero, so the weighted sum over the power
fibre is zero. The character values used in this calculation agree with
$\theta$ throughout the fibre since every root of a regular power is regular.

Take covering Haar measure and its pushforward $\eta$ under projection.
Use `KPStarOrbitalMatch.averaged` and `PowerTransfer.integral_transfer` with
ordinary density $\theta$, zero covering density and zero scalar. Conjugacy
invariance on regular classes follows from uniqueness of local character
values. The weighted sum identity is exactly the vanishing just proved.
The transfer thus gives

$$
  0=|n|_F^2\int \theta(x)f(x)\,d\eta(x).
$$

Cancel the nonzero Jacobian and use the character integral. Scaling $\eta$
to the prescribed Haar measure preserves zero trace, contradicting the hypothesis. Applying the lemma
to the values for the principal series rules out the vanishing transform.
