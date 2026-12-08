# Multiplication and conjugation in the real unipotent exponential chart

The exponential homeomorphism of `HarrisRealUnipotentChart` transports radical
multiplication to \(X+Y+\frac12[X,Y]\). Triple products of positive Witt
directions vanish in the real tensor algebra, so \([X,Y]\) is central in the
positive Lie algebra and the quadratic exponential identities prove the group
law. The inverse in these coordinates is \(X\mapsto -X\).

A point \(p\) of the real isotropic-line stabilizer acts on the radical by
conjugation since the radical is the kernel of the parabolic projection.
The quadratic logarithm commutes with the inner algebra homomorphism
\(X\mapsto pXp^{-1}\) formed from the underlying unit of \(p\). This gives
the real linear equivalence `harrisRealUnipotentAd` on the positive Lie
algebra. The multiplication law expresses the commutator
\(p^{-1}\exp(-X)p\exp(X)\) in exponential coordinates as
\[
  X-\operatorname{Ad}(p^{-1})X
     -\tfrac12[\operatorname{Ad}(p^{-1})X,X].
\]
