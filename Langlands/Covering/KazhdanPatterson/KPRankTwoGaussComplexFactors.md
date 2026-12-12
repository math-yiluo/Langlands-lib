# Diagonal weights in the complex Jacquet integral

The comparison in §II.3 of Kazhdan and Patterson's *Metaplectic forms*,
p. 134, uses the local Jacquet integral with a left torus representative
and a right diagonal. The right diagonal contributes a weight after Weyl
conjugation and a Jacobian from the substitution in the additive variable.

`kpRankTwoGaussComplexWeylWeight` is the product of the normalized local
Whittaker weight at the Weyl conjugate and the complex Haar Jacobian
\(\lvert a\rvert^2\), where \(a\) is the complex entry of the right diagonal.

`kpRankTwoGaussComplexJacquetIntegral_eq_weights` works with a complex
splitting in product coordinates. The Weyl lift has central coordinate one.
Conjugating the right diagonal exchanges \(a\) and \(1\) and preserves its
central coordinate. The proof applies
`kpRankTwoGaussComplexWeight_eq` to the left diagonal and to that conjugate
in the translated Jacquet identity. The remaining integral is over
\(\mathbb C\), with the original additive character evaluated at
\(-e^{-1}(ax)\) for the completion isomorphism \(e\).
