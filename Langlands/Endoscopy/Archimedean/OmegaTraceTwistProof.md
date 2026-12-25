# Trace identities for scalar modifications

`Langlands.Endoscopy.Archimedean.omegaTraceTwist` proves `OmegaTraceTwistStatement`. The proof compares the vector integrals in the chart formula of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.1.2, pp. 427–428, giving the scalar identity used in IV.1.6, p. 438.

## Uniqueness of the trace

`OmegaRepresentation.HasTrace.unique` proves the first conjunct. Two trace-class operators $T$ and $S$ witnessing the trace relation for the same chart, measure and function satisfy $Tx=\int_G f(g\delta)\pi(g)A(\delta)x\,d\nu(g)=Sx$ for every vector $x$. Extensionality gives $T=S$, hence equality of their traces.

## Modification of the operators

Write $\chi$ and $m$ for the scalar factors of the `Multiplier` on the group and the twisted space. On a vector $x$ the modified integrand at $g$ is
\[
 f(g\delta)\chi(g)\pi(g)(m(\delta)A(\delta)x)
   = m(g\delta) f(g\delta)\pi(g)A(\delta)x.
\]
This uses linearity of $\pi(g)$, commutativity of complex multiplication and the left transformation law $m(g\delta)=\chi(g)m(\delta)$. The two integrands are therefore equal as functions on $G$, so in `OmegaRepresentation.hasTrace_modify` the same trace-class operator witnesses both sides: equality of functions transports integrability as well as the integral equality for each $x$. This gives the second conjunct.

Finally, `OmegaRepresentation.hasTrace_modify_inv` applies this equivalence to $m^{-1}f$ and cancels $m$ pointwise using its nonvanishing, which gives the third conjunct. The theorem `omegaTraceTwist` assembles the three results.
