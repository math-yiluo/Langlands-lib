# Integral directions and parabolic factorizations

The local weights in Halleck-Dubé §16.1 use the negative heights of the
rational parabolics with a common Levi subgroup. This module derives a
reduction of positivity for those heights to an inequality on the rational
points of a unipotent radical. The reduction follows the argument of
`CentralizerPositivityReduction` in the setting of `LocalLieFamily`.

For an integral Levi datum, `LocalLevi.modelVector` chooses an extension of
a rational cocharacter of the specified torus to the ambient integral model.
It extends the cocharacter in the torus model using `torusModelCocharacter`,
then composes with the integral inclusion. The generic fibre recovers the
original cocharacter in the group. Reductivity of the model consequently
gives `adjoint_position` by the integral adjoint action theorem.

`chart_factor` writes a rational point as $m n k$ for any chart, where
$m$ lies in the given Levi, $n$ belongs to the chart radical and $k$ is
integral. The chart covering gives the parabolic and integral factors.
The dynamic decomposition splits the first factor, and the centralizer
identity identifies the first subgroup with the Levi. The factorization
does not require a choice of integral extension.

A character of the parabolic is trivial on the unipotent subgroup of
a cocharacter factoring through it. Applying this to characters pulled
back along the Levi retraction shows that left multiplication by a radical
point preserves the chart height. In particular its own height is zero.
For charts $P,Q$, factor $g=m n k$ at $Q$. The integral factor disappears
from both heights, and the common translation from $m$ cancels. Thus
`exists_neg_chamberHeight_sub` gives

$$-H_P(g)+H_Q(g)=-H_P(n).$$

`positive_of_radical` deduces positivity if for each adjacent pair the
right hand side lies on the required closed ray for every $n$ in the
radical of $Q$. This implication leaves the ray condition as a hypothesis.
