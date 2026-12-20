# Jacquet integration on a common outer radical

This module gives a sufficient condition for `SliceDescent` in the
nonarchimedean general linear group. It separates the change of variables
in Jacquet integration in stages from the comparison of linear forms.
The motivation is the reduction to a merged pair of adjacent blocks in
AGIKMS v3, §§2.1–2.3, especially the proof of Lemma 2.2.1 on p. 39.

For a full block decomposition and an inner block decomposition,
`JacquetChart` requires a measure-preserving map from the product of the
inner Jacquet domain and an outer space to the full Jacquet domain. Each
inner fiber is a closed embedding. Write $x$ for the inner variable,
$y$ for the outer variable, $e$ for this map and $w,w_2$ for the two long
representatives. The chart requires

$$
w^{-1} e(x,y) = \iota(w_2^{-1}x) g(y), \qquad
\delta(w_2^{-1}x)=1.
$$

Here $\iota$ embeds the inner group and $\delta$ is its outer half
modulus. The inverse entrywise character of $e(x,y)$ must be the inverse
inner character of $x$ times the prescribed unit $\chi(y)$.

`JacquetChart.eval` applies these equations to a full section with
compactly supported scalar cell restriction and a family of inner
sections. It assumes equality of their scalar evaluations after removing
the outer half modulus. The equations factor the full scalar integrand,
so `jacquetEval_of_fibers` expresses its Jacquet value as the outer
integral of the inner values weighted by $\chi$.

`TestsOnCell` requires a stable space of sections with compactly supported
scalar restrictions that detects all character forms. Given this in both
orders, `sliceDescent_of_charts` first uses `SliceMatch.compare` to pass
to such sections. The two charts must have common outer space, s-finite
measure, base point, weight, embedding and half modulus. At each parameter
the full inducing form must factor through contraction by an outside
functional followed by the pair form. On the original side the evaluation
rule for `adjacentPairSlice` then gives the scalar identity required by
`JacquetChart.eval`. On the exchanged side `TargetSlices` supplies the
same identity after inverse tensor reindexing. Equality of pair values
at every ambient point gives equality of the two outer integrals.

The construction of compatible charts, detection on the cells and
factorization of the inducing form remain hypotheses of this result.
