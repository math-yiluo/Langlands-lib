# Recognizing finite-index Hilbert induction

`HilbertRepresentation.IsCosetResolution` describes the identity coset in a
finite quotient model. Given a quotient map $p:G\to I$ with section $s$,
a representation $\delta$ and bounded maps $f:E\to V_\delta$ and
$r:V_\delta\to E$, require $rf=1$, $r=f^*$ and $r\delta(g)f=0$ whenever
$p(g)\ne 1$. The translates of $fr$ satisfy
\[
  \sum_{a\in I}\delta(s(a))fr\delta(s(a)^{-1})=1.
\]
These identities abstract the inclusion, evaluation and sum formula in
`FiniteIndexInducedTrace` and `FiniteIndexCosetProjection`. The quotient
labels can be changed by an isomorphism using `IsCosetResolution.reindex`.

`IsCosetResolution.exists_inductionEquiv` takes $I=G/U$ with $U$ normal.
Suppose $\delta$ is unitary and $f$ intertwines a representation $\pi$ of
$U$ with the restriction of $\delta$. The isometry of $f$ implies unitarity
of $\pi$, so $r$ also intertwines and $fr$ commutes with $U$. Hence a
conjugate of $fr$ depends only on the coset. Use inverse cosets to rewrite
the sum with representatives $\operatorname{out}(a)^{-1}$.

The map $y\mapsto (r\delta(\operatorname{out}(a))y)_a$ preserves the inner
product by this rewritten sum. A preimage of $(z_a)_a$ is the sum of
$\delta(\operatorname{out}(a)^{-1}) f z_a$ over $a$, since compression
kills the off-diagonal terms. Intertwining follows from the coset cocycle
formula and equivariance of $r$.

When $U=H\cup Hc$, `IsCosetResolution.scalarExtensionInduction` constructs
$\pi(u)=r\delta(u)f$ using just the action of $H$ and the prescribed scalar
on $c$ on the embedded space. These two checks imply stability and hence
multiplicativity of the compression.

Conversely `exists_cosetResolution_of_inductionEquiv` transports the
identity inclusion and evaluation through any unitary equivalence with the
finite-index model of a unitary inducing action. The identity coordinate
is corrected by the action of its chosen representative, whose inverse is
its adjoint. The vanishing and sum identities then follow from the coset
formulas for that model.
