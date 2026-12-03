# Removing the unitary split-centre character of a weighted test

Fix a number field \(F\), an affine group \(G\) locally of finite type, a
closed matrix embedding, a maximal compact, and the smooth structure and
differential commutator at infinity. Let \(\Phi\) satisfy
`IsLogSquareIntegrableAutomorphicForm`. Thus \(\Phi\) is automorphic, has a
unitary positive split-centre character \(i\nu\), and is square-integrable
on the full rational quotient after division by some power of its quotient
logarithmic height.

`normOneInvariantTest` chooses a smooth rational-invariant adelic function
whose evaluation is logarithmically square-integrable and invariant under
left multiplication by the positive split centre. Its values on
\(G(\mathbb A)^1\) agree with those of \(\Phi\).

The function is obtained by multiplying \(\Phi\) by the ambient character
of \(-i\nu\). `ambientImaginaryTwistAutomorphic` supplies automorphy.
Multiplicativity and the cancellation of opposite parameters give
split-centre invariance. To retain the weighted \(L^2\) condition, the
proof descends measurability through the rational quotient using rational
invariance. Evaluation at the chosen coset representative is then
measurable. The same logarithmic power works because the twist has
absolute value one. On the norm-one group the adelic character logarithm
vanishes, so the twisting factor equals one.

This is a consequence of the norm-one and split-centre decompositions in
P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics
426 (2023), 109107, journal pp. 5–6, and the parameter character on p. 9.
It prepares the norm-one pairing of a weighted test with a split-centre
invariant packet for the integration by parts of Lemma 7.4, pp. 31–32.
