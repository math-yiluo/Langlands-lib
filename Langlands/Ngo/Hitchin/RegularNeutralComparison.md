# Neutral reduction in a generically regular family

`RegularNeutralComparisonStatement` applies the comparison of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 4.10.2,
pp. 71–72, in the setting of §5.5, pp. 98–99, and the opening of
§6.1, p. 104.

Let \(X\to B\) be a smooth proper curve of relative dimension one with
geometrically connected fibres. Consider a family of parameters over
\(A\to B\) such that the preimage of the specified regular open in the
coefficient space meets every curve fibre. Take a smooth affine
commutative group scheme \(J\) over the coefficient space with
geometrically connected fibres over that open, and an inclusion
\(J'\to J\) of its relative identity component.

The statement asserts smoothness of \(J'\) and affineness of both
specialized groups over every geometric test curve. At every
algebraically closed field point \(s\) of \(A\) it asserts
\[
  \operatorname{Anisotropic}(X_s,J_s)
  \quad\Longleftrightarrow\quad
  \#\pi_0(\mathcal P_{J'_s})<\infty .
\]
Here the groups on \(X_s\) are the pullbacks along the specialized
parameter, and the left side means finiteness of the Picard components
for \(J_s\). Finally, both groups evaluated along any mark that lies
in the regular locus throughout the family have geometrically connected
fibres over \(A\).

The nonempty regular open on each geometric curve is the reason one can
apply neutral reduction there. Surjectivity with finite kernel on
components explains why finiteness can be tested on the neutral model.
Only affineness on these individual curves is asserted for the neutral
group. For the original generically regular base the locus hypothesis
is `genericallyRegular_regularParameter`.
