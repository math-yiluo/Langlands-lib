# Adjoint of normalized intertwining operators

`adjoint` proves `Langlands.NormalizedIntertwining.AdjointStatement`, the compact Hermitian adjoint identity for the normalized operators corresponding to property (4) of Mœglin and Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS (4) 22 (1989), §I.1 and §II.3.

The proof applies `adjointReduction` to `unnormalizedAdjoint` and
`unitaryPairFactorConjugationProof`. The unnormalized adjoint introduces a
translation by \(w_{\sigma^{-1}}w_\sigma\). Its scalar action on the inducing
tensor is the sign from conjugating the Rankin–Selberg epsilon factors. The
reduction uses this agreement to prove the equality of the compact pairings
with denominators cleared on a common convergence cone. Analytic uniqueness
extends the equality to every parameter of the rational compact picture.
Regularity lets the proof divide by the denominators at the requested
parameter. See `AdjointReductionProof` for the details.
