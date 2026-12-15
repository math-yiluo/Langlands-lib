# Weights at conjugate embeddings

Let $v$ be a complex place and let $b$ choose one embedding in the pair at $v$. Write $a_b$ for its weight. The coefficient weight `complexCoefficientAt` is $\kappa_b=-w_0 a_b$, where $w_0$ reverses the order. It is strictly decreasing for strictly decreasing input weights.

For a conjugate self-dual cuspidal operator realization over a totally complex CM field, suppose its infinitesimal character has the specified strictly decreasing integral highest weights. Then `complexPlaceWeight_baseChange` proves
\[
  (a_b,a_{\neg b})=(-w_0\kappa_b,\kappa_b).
\]
The identity covers both choices of the embedding.

## Origin and argument

`complexPlaceWeight_block` gives the characters of the two central subalgebras. The intertwiner `complexPairAction_adjoint` also intertwines their enveloping actions. The twisted scalar is the upper character of the negative reversed weight of the opposite block by `lift_twistHarris_centralElement`. Evaluating on a nonzero vector gives equality of the two upper characters. The argument for injectivity on dominant weights follows `HarrisKottwitzCompactTypeUniqueness`. Equality of upper characters gives a permutation of shifted weights, and strict decrease of their real parts forces equality in order. Cancelling the shifts gives the claimed weight relation.
