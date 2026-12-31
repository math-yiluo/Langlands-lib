# Integral normalizer representatives from opposite root factors

`normalizerDecomposition_of_oppositeFactorFixer` reduces
`NormalizerDecompositionStatement` to `OppositeFactorFixerStatement`. The
geometric implication in the latter statement is an input to this module.

## Rank one

Take a chart normalized by the given words and realizing the transport, a
position \(v\) for the transport, and a maximal split torus \(S\) whose
geometric points lie in the chart torus. Assume `WaldspurgerGood` and the
rank bound of `NormalizerDecompositionStatement`. Write \(K_v\) for the full
fixer `C.Fixes v` defined by the height and all the split Lie algebra
bounds. For any relative root \(\alpha\) take
\[
 z\in U_\alpha(F),\qquad l,r\in U_{-\alpha}(F),\qquad
 lzr\in N_G(S)(F).
\]
`OppositeFactorFixerStatement` asserts that if \(z\) does not fix \(v\)
then \(r\) fixes \(v\). It requires only the right factor and includes
multipliable roots.

This is a chart formulation motivated by T. Kaletha and G. Prasad,
*Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, Lemma 5.3.1, printed
p. 188. Their assertion gives both factors in the parahoric of a point of
the apartment when \(z\) is outside that parahoric. To deduce the chart
assertion by that lemma one would need a point in the apartment of the
**prescribed** \(S\) with parahoric contained in \(K_v\). Indeed, exclusion
from the full fixer then implies exclusion from the parahoric. The
identification of the point and this containment are not proved here.

## From rank one to a covering

The proof follows the rank-one and generation argument of
`Langlands.Geometry.Building.IwasawaDecompositionReduction`, related to
Kaletha–Prasad, Lemma 5.3.2(1) and Theorem 5.3.3, pp. 189–190.
It works with any subgroup \(K\) satisfying the right-factor condition.
Fix a generic cocharacter \(\nu\) of \(S\), and write \(B\) for the
rational points of its minimal parabolic and \(N=N_G(S)(F)\).

* `normalizer_mul_root_mem_of_oppositeFactor` puts \(nz\) in \(BNK\)
  for \(n\in N\). If \(n\alpha\) pairs positively with \(\nu\), then
  \(nzn^{-1}\in B\). For negative pairing, the case \(z\in K\) is
  immediate. Otherwise \(z\ne 1\), so `rootRankOneFactorization` supplies
  the pair above. Now
  \[
  nz=(nl^{-1}n^{-1})\,(n(lzr))\,r^{-1}.
  \]
  The first factor lies in \(B\) by positivity of \(-n\alpha\), the
  second lies in \(N\), and the third lies in \(K\) by hypothesis.
* `exists_parabolic_normalizer_of_oppositeFactor` uses the relative Tits
  system. The set \(BNK\) contains \(1\) and is stable on the left by
  \(B\). For a representative \(n_0\) of a simple reflection, write
  \(b=b'z\) by simple-root parabolic factorization with
  \(n_0 b'n_0^{-1}\in B\). The preceding result applied to \(n_0n\)
  and \(n^{-1}zn\) gives \(n_0bnk\in BNK\). Thus `mem_of_stable`
  gives \(G(F)=BNK\).

## Choice of parabolic and the integral representative

`Chart.Restricts.exists_direction` supplies a cocharacter defining the
given parabolic \(Q\) in the chart apartment. It commutes with \(S\), so
maximality factors it through \(S\). Refine the resulting cocharacter to
a generic \(\nu\) preserving its weak sign constraints. By
`relativeRootSignInclusions`, the minimal parabolic for \(\nu\) lies in
\(Q\). Applying `map_mem_leviRadical` on rational points gives
\(B\subseteq\texttt{J.leviRadical}\).

Take \(K=\texttt{U.compact.K}\), which equals the full fixer at \(v\) by
`U.full`. Write \(g=bnk\) using the covering. Since \(F\) is infinite,
`normalizerPointsInfiniteField` identifies both scheme-theoretic groups
of rational points with the group-theoretic normalizer and centralizer of
\(S(F)\). Apply the normalizer hypothesis at the base point \(v_0\) to
\(n^{-1}\). It gives \(d\) fixing \(v_0\) with the same action on
\(S(F)\) as \(n^{-1}\). Thus \(nd\) centralizes \(S(F)\) and belongs
to \(B\). The element \(d^{-1}\) normalizes \(S(F)\) and is integral
by `Y.base.points`. The equality \(g=(b(nd))d^{-1}k\) gives the required
cell membership via `mem_cell_iff`.
