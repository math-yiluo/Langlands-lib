# Constructing the twisted distribution character

`omegaCharacter` proves `OmegaCharacterStatement`. Fix a base point
$\delta$. For an ordinary test $\phi$, `chartAction` is the product
$\pi(\phi)\widetilde\pi(\delta)$. The multiplicity bound gives trace
class for the first operator by `isTraceClass_integrated_globalTest`.
The ideal property gives trace class for the product, so its trace is
linear in $\phi$.

For $\phi(x)=f(x\delta)$ the vectorwise integrand is
$f(x\delta)\widetilde\pi(x\delta)v$. Changing $\delta$ to $a\delta$
therefore amounts to right translation by $a$ in the integral. Haar
measure on this real reductive group is right invariant. The measurable
equivalence of the top subgroup with the group identifies the integral
with the one in `HasTrace`. Any two operators satisfying that relation
agree on every vector, giving uniqueness of the functional.

On tests supported in a fixed compact subset of a coordinate chart,
the ordinary integrated action is continuous in operator norm. Indeed
its norm is bounded by the order-zero seminorm times the measure of the
compact image times a uniform bound for the action there. Precomposition
by $\widetilde\pi(\delta)$ preserves this continuity.
The private lemma `bound_operatorTrace_onCompactTests` of
`Langlands.Representation.Archimedean.HarishChandraCharacterDistribution`,
reached with `open private`, now bounds the trace by a finite sum
of derivative seminorms, using uniform boundedness for the partial sums
of the diagonal coefficients in a Hilbert basis. Restricting a manifold test to the chart
and extending back gives the required local distribution estimate.

For $f_g(\gamma)=f(g^{-1}\gamma g)$ the chart at $\delta g^{-1}$ gives
$f_g(x\delta g^{-1})=f(g^{-1}x\delta)$, hence another smooth compactly
supported test. Substituting $x=gy$ and applying the twisted right action
law gives $\omega(g^{-1})\pi(g)T\pi(g^{-1})$, where $T$ is the original
operator. Trace cyclicity yields the asserted covariance.
