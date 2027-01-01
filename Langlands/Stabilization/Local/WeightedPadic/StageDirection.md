# One direction of the comparison in stages

`StageDirection.compare_of_den_ne` compares one pair of continued standard
operators at parameters \(s,t\) with nonzero denominators, related by
\[
  \operatorname{phase}(y,t)
  =\operatorname{phase}(y,\nu)\operatorname{phase}(\rho y,s),
  \qquad \rho=\texttt{projectLinear}\ Q\ d\ e.
\]
The identifications of the two source spaces and the two target spaces
are given by evaluation of the inner model at the identity on the common
compact subgroup. The conclusion intertwines the operators up to a
nonzero scalar independent of \(s,t\). The lemma `StageDirection.compare`
specializes this result to regular parameters.

## Heights and sections

Decompose a group element using the refined chart \(P\), then split the
radical into inner and outer factors by the
[radical product](CompositeRadicalProof.md). This also gives a
decomposition for the outer chart \(L\). The inner unipotent factor
has height zero. Thus projecting the refined parabolic height gives the
outer parabolic height. On the radical quotients `project_qHeight` applies
this identity to representatives with the same image in the ambient group.

For corresponding sections \(f,g\) at parameter zero, the function
\(x\mapsto (B.T(f(x)))(1)\) is a section at inner parameter \(\nu\)
by [normalized transitivity](TwistedStagesProof.md). It agrees with
\(g\) on the compact subgroup. Expanding both by covariance at a refined
decomposition of \(x\) gives
\[
  (B.T(f(x)))(1)=
  \operatorname{phase}(\operatorname{parHeight}_P(x),\nu)\,g(x).
\]

## Scalar comparison

Use the [homeomorphism of radical quotients](StageRadicalQuotientProof.md)
and denote its positive measure multiplier by \(c\). At a fixed compact
argument test the refined output by any algebraic linear form \(l\), and
test the outer output by \(v\mapsto l((B.T(v))(1))\).
The height and section identities make the two phase-weighted integrands
agree on corresponding representatives.

The [coefficient comparison](StageCoefficient.md) now applies, using
\(c\,l\) on the refined side to incorporate the change of measure.
Cancel the two nonzero denominator values and use separation by algebraic
linear forms. Equality on the compact subgroup determines the target
sections, and injectivity of the refined target parametrization gives
the claimed operator identity.
