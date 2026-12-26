# Central translation of nonarchimedean matching measures

Fix a `LocalMatching` over a nonarchimedean local field of characteristic
zero. Let $z,w$ be central points in the source and auxiliary group such
that the geometric norm of $z$ is the projection of $w$.
`LinkedMeasuresStatement` is an internal consequence of `CentralNormStatement`
and `CentralizerNormStatement` for the measure convention of
`SimultaneousTransfer.MatchingRows`.

For every rational match $(\delta,p)$ the identity on group elements
identifies the neutral source centralizers at $p$ and $zp$ by a
measure-preserving topological group isomorphism. In particular, the
normalized neutral orbital integral at $zp$ equals the one at $p$ with
test $f_z(x)=f(zx)$. The hypothesis of a match matters. The local measure
condition in `NormData.CompatibleMeasures` only relates the Haar measures
on such pairs. On the target side the required compatibility under
central translation is part of `StableSpace`.

For a strong auxiliary row $\delta$ and its translated row $\varepsilon=w\delta$,
let $R$ be any set of representatives supplied by `NormData.Representatives`
for $\delta$. The translated matching row evaluated at $f$ is

$$
\sum_{p\in R} d(\theta^*)^{1/2}
  \Delta(\varepsilon,zp)\,[I_p(F):I_p^\circ(F)]^{-1}\,I_p(f_z),
$$

where the scalar is `NormData.twistRoot`, the index counts rational
components as in `Source.index`, and $I_p(f_z)$ denotes the normalized
neutral orbital integral. The sum is zero for an empty row. The factor
is evaluated on the translated pair, so the formula requires no
transformation law for the factor under central translations. This
allows one to compare rows using the variation of the factor at a finite
set of pairs.
