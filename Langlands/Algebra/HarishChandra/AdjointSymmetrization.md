# Adjoint equivariance of enveloping symmetrization

Let \(L\) be a complex Lie algebra. The adjoint action of \(X\in L\) on the symmetric algebra is the derivation induced by \(\operatorname{ad}X\), and its action on the enveloping algebra is commutation with the image of \(X\). The theorem `commutatorMap_symmetricAlgebraSymmetrize` shows that normalized symmetrization intertwines these two actions.

On an ordered generator product the Leibniz rule sums over positions, replacing the letter at each position by its bracket with \(X\). For each permutation in the normalized average, reindexing this position sum by the permutation matches the corresponding differentiated symmetric product. The quotient map from the tensor algebra carries generator words to these symmetric products. Equality on generator words and surjectivity of the quotient map give equality on the whole symmetric algebra.

If a symmetric element is killed by all the adjoint derivations, its symmetrization commutes with every Lie generator. The Lie generators generate the enveloping algebra, so the resulting element is central. `centralSymmetrization` packages it in the center.
