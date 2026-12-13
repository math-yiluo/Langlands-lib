# Uniform contraction of block translates

`BlockProjection` records a continuous homomorphism \(q\) to the linear
group taking \(M\) into the block diagonal subgroup and identifying \(N,O\)
topologically with the upper and lower radicals. This describes both the
identity projection and the projection of a locally split cover. Uniqueness
of the lower, diagonal and upper factors follows by projecting, using linear
Iwahori factor uniqueness for the full group, lifting the two radical factors
by injectivity, and cancelling them to recover the middle factor.

`eventually_character` applies `Jacquet.ContractingTrace.character` under
these projection hypotheses, closedness of the three subgroups, normalization
of both radicals by the middle subgroup and a central contraction \(t\) with
an opposite basis. Fix one compact open subgroup \(K\) in that basis. Write
\(z\) for the block scalar determined by the units \(a_i\), and \(X\) for
the block embedding of the fixed tuple. If \(q(m)=z^jX\), then
\[
q(t^{-1}m)=z^j d=d z^j,\qquad d=q(t)^{-1}X.
\]
The compact sets to contract are the images of \(K\cap N\) and \(K\cap O\)
conjugated by \(d\) and \(d^{-1}\), respectively. Continuity of the inverse
radical equivalences gives neighborhoods of the identity small enough to
lift into \(K\). Strict increase of normalized absolute values gives
\(\lvert a_i/a_k\rvert<1\) for \(i<k\). By `strictPowersEventuallyDeep`
and `uniformCompactBlockContraction`, conjugation by \(z^j\) on the first
compact set and by \(z^{-j}\) on the second eventually reaches those
neighborhoods. Thus \(t^{-1}m\) is positive with one bound on \(j\) for
all lifts. The character comparison uses this bound for all ambient values
of the given admissible representation with admissible Jacquet action.

`linear_basis` supplies the central contraction on the linear group. Positive
block count excludes rank zero. Strict monotonicity of the real norm map on
the discrete value group converts the absolute value inequalities into the
valuation inequalities of `hasOppositeIwahoriContractionBasis_blockScalar`.
