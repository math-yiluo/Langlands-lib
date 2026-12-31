# From transport of constant terms to conjugation of induced traces

`parabolicConjugationReduction` proves `ParabolicConjugationReduction`. It uses the orbital assertion `TransportConstantTerm` and the density assertion `TwistedDensityStatement` as hypotheses. The proof works with the given admissible representation and endomorphism throughout.

Let $k$ be the normalized constant term of $f$ for the first parabolic. Write $e(m)=E.f(m)a$ for the change of coordinates and let $c$ be the positive ratio of the pushforward of the first Levi Haar measure under $E.f$ to the second one. Right translation by $a$ preserves the second measure by unimodularity. Thus $e$ gives the same ratio $c$. On the second Levi take the test
$$
g(e(m))=c\,\omega(x)k(m).
$$

The helper `trace_transport` proves that evaluating the transported trace at $k$ is the same as evaluating the original twisted distribution at $g$. It identifies the two finite-rank endomorphisms before taking the trace. Pair their values at $v$ with an arbitrary linear form $\ell$. In the first integral the factor $\omega(x)\pi(a)A$ gives the matrix coefficient $\omega(x)\ell(\pi(e(m))Av)$. Change variables by $e$ and absorb both the measure ratio and the scalar into the test. This gives the second integral.

By `TransportConstantTerm`, the difference between $g$ and the second normalized constant term lies in the orbital kernel. The intertwining relation for $A$ and unimodularity imply the required covariance of the twisted distribution by `twistedDistribution_pullback_of_intertwines`. Convert orbital vanishing to the normalized vanishing condition using `TraceCriterion.normalized_zero_iff` and apply density on the second Levi. This kills the difference and proves equality on every $f$.
