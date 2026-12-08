# Adjacent pair slices in complex singleton induction

Let \(f\) be a compact-finite section induced from singleton complex
characters with parameters \(s\), and let \(k\) be in the ambient unitary
compact subgroup. For the block embedding \(E\) of \(\mathrm{GL}_2(\mathbb C)\)
in positions \(p,p+1\), `ComplexAdjacent.pairSlice` sends \(f\) to the
section \(u\mapsto f(E(u)k)\). Its spectral parameters are the entries
\(s_p,s_{p+1}\) shifted by the common modulus correction \((n-2-2p)/2\).
The construction uses the characterization of singleton induction as a
complex standard module and `ComplexBlock.res` on the right translate
by \(k\).

`ComplexAdjacent.pairSlice_changeExponents` shows that taking the slice
commutes with identifying the sections at different spectral parameters
by their compact restrictions. The embedding takes unitary matrices
to unitary matrices, so both sections agree on the compact subgroup of
\(\mathrm{GL}_2(\mathbb C)\). Iwasawa decomposition and the induction
covariance then give equality on the whole group.

`ComplexAdjacent.complexAdjacentSliceIntegral` proves the adjacent
integral comparison in `ComplexAdjacent.ComplexAdjacentSliceIntegralStatement`.
The signed chart in dimension two maps under \(E\) to the ambient
signed chart, by comparing its entries in and outside the two rows.
Evaluation at the unique inversion coordinate preserves the product
measure on each side. The two chart integrands agree by the formula for
the slice and multiplicativity of \(E\).

This comparison is derived from the inversion integrals defining the
unnormalized operators in Mœglin–Waldspurger, §I.1. [Le spectre résiduel de GL(n)](https://www.numdam.org/articles/10.24033/asens.1595/)
