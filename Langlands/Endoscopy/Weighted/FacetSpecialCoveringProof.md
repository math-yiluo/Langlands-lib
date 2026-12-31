# Iwasawa covering at a special chart position

The theorem `specialCovering` proves `SpecialCoveringStatement` by applying
`specialCovering_of_oppositeFactorFixer` to `oppositeFactorFixer`.
Let \(K\) be the integral points of the given model at the special
position \(v\). By `Chart.Base.points`, membership in \(K\) is equivalent
to fixing \(v\) in the sense of `Chart.Fixes`. Write \(H\) for the
maximal split torus supplied by `Chart.Base.special` and \(Q(F)\) for
the image of the parabolic on rational points.

The first step puts a minimal parabolic for \(H\) inside the prescribed
parabolic image \(Q(F)\). Use `parabolicDynamic` and
`IsRationalLeviSubgroup.exists_centralCocharacter_of_dynamicParabolic`
to obtain a cocharacter central in the specified Levi whose composite
with the Levi inclusion defines \(Q\). As in `Chart.Restricts.exists_direction`,
centrality places it in the Levi apartment and restriction takes it into
the ambient apartment. This argument uses only the parabolic and Levi
hypotheses, so it does not require a covering for \(Q\). The cocharacter
commutes with \(H\) and factors through it by maximality. Refine the
resulting cocharacter to a generic one preserving the required root
signs. By `relativeRootSignInclusions` its minimal parabolic \(B\)
satisfies \(B(F)\subseteq Q(F)\).

If a relative root element is outside \(K\), it moves \(v\). By
`oppositeFactorFixer` the right factor in any opposite root factor
pair for that element fixes \(v\), so it belongs to \(K\). This is
the hypothesis of `exists_parabolic_normalizer_of_oppositeFactor`. Thus every
\(g\) can be written \(y n c\) with \(y\in B(F)\), \(n\) normalizing
\(H\), and \(c\in K\). Apply specialness to \(n^{-1}\). It gives a
fixer \(d\in K\) with the same conjugation action as \(n^{-1}\) on
\(H(F)\). Since the local field is infinite, `normalizerPointsInfiniteField`
identifies the rational normalizer and centralizer with those computed
on rational points. Consequently \(n d\in Z_G(H)(F)\subseteq B(F)\).
Now
\[
  g = \bigl(y(n d)\bigr)\bigl(d^{-1}c\bigr)
    \in Q(F)K .
\]
