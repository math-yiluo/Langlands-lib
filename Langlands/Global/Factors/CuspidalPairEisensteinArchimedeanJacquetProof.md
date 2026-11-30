# The archimedean Jacquet integral for a pair of cuspidal Whittaker spaces: proof

## Statement proved

`Langlands.Global.cuspidalPairEisensteinArchimedeanJacquet :
CuspidalPairEisensteinArchimedeanJacquetStatement.{u}` proves the Library statement
`Langlands.Global.CuspidalPairEisensteinArchimedeanJacquetStatement` of
[CuspidalPairEisensteinArchimedeanJacquetStatement](CuspidalPairEisensteinArchimedeanJacquetStatement.md),
unchanged and in the same universe `u`.

Set \(N=r+t+2\) and let \(P=MU\) be the upper block parabolic of \(\mathrm{GL}_N\) with blocks
\(r+1\), \(t+1\). For a number field \(F\) with compact `AdeleQuotient F`, two actual cuspidal
realizations `T`, `T'` of \(\mathrm{GL}_{r+1}\) and \(\mathrm{GL}_{t+1}\) with unitary central
characters, a standard additive character \(\psi\), and a finite set \(S\) of finite places for
which \(W=\) `whittakerSpace T ψ hψ S` and \(W'=\) `whittakerSpace (dualRealization T') ψ hψ S`
are nonzero, the statement asks at every \(s_0\) with \(\operatorname{Re}s_0=0\) for:

- a smooth function \(f\) on \(\mathrm{GL}_N(F_\infty)\) with
  `IsInducedSection (leviWhittakerSpace W W') f`: left invariant under \(U(F_\infty)\), with
  normalized slices \(m\mapsto\delta_P(m)^{-1/2}f(mk)\) in the span of the products
  \(W_1(m_1)W_2(m_2)\), \(W_1\in W\), \(W_2\in W'\), and with finite-dimensional span of right
  \(K_\infty\)-translates;
- a function \(c\) meromorphic on \(\mathbb C\), analytic and nonzero at \(s_0\), and a real
  \(\sigma\), such that for \(\operatorname{Re}s>\sigma\) the integrand
  `jacquetIntegrand ψ f s`, \(X\mapsto f(w\,u'(X))\,H(w\,u'(X))^s\,\overline{\psi(u'(X))}\),
  is integrable for `archimedeanOpenCellHaar F r t` with integral \(c(s)\).

## Proof

The Lean proof is a single term,
```
cuspidalPairEisensteinArchimedeanJacquetLocalReduction
  ⟨archimedeanTwoBlockJacquetReal, archimedeanTwoBlockJacquetComplex⟩
```
combining three results of the Library.

1. **The reduction.** `Langlands.Global.cuspidalPairEisensteinArchimedeanJacquetLocalReduction`
   (module `Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetLocalReduction`, see
   [its page](CuspidalPairEisensteinArchimedeanJacquetLocalReduction.md)) proves
   `CuspidalPairEisensteinArchimedeanJacquetLocalReductionStatement`, the implication
   `ArchimedeanTwoBlockJacquetStatement → CuspidalPairEisensteinArchimedeanJacquetStatement`. It
   takes standard-module parameters of `T` and `dualRealization T'` at every real and complex
   place and the additive components of \(\psi\) there, applies the local statements place by
   place, and forms the global section as the product of the local sections, the global
   continuation as a positive multiple of the product of the local continuations, and the
   threshold as \(\sum_v|\sigma_v|+\sum_w|\sigma_w|\). The archimedean open-cell Haar measure is a
   positive multiple of the product of the local Haar measures, and the global integrand is the
   product of the local integrands.
2. **The real places.** `Langlands.Global.archimedeanTwoBlockJacquetReal` (module
   `Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanLocalJacquetRealProof`, see
   [its page](CuspidalPairEisensteinArchimedeanLocalJacquetRealProof.md)) proves
   `ArchimedeanTwoBlockJacquetRealStatement`: for real block lists \(d_1,d_2\) of total ranks
   \(r+1\), \(t+1\), every \(a\in\mathbb R^\times\) and every \(s_0\in\mathbb C\), the local
   two-block Jacquet integral of some induced section with slices in the product span of the
   exact models `realWhittakerModel r d₁ a` and `realWhittakerModel t d₂ a` converges on a
   right half-plane and equals there a function meromorphic on \(\mathbb C\), analytic and
   nonzero at \(s_0\).
3. **The complex places.** `Langlands.Global.archimedeanTwoBlockJacquetComplex` (module
   `Langlands.Global.RankinSelberg.ComplexTwoBlockJacquetProof`, see
   [its page](../RankinSelberg/ComplexTwoBlockJacquetProof.md)) proves
   `ArchimedeanTwoBlockJacquetComplexStatement`, the same assertion for lists of complex
   characters of lengths \(r+1\), \(t+1\), \(a\in\mathbb C^\times\) and the exact models
   `complexWhittakerModel`.

The anonymous constructor pairs the two local theorems into
`ArchimedeanTwoBlockJacquetStatement`, which is defined as the conjunction
`ArchimedeanTwoBlockJacquetRealStatement ∧ ArchimedeanTwoBlockJacquetComplexStatement` in
[CuspidalPairEisensteinArchimedeanLocalJacquetStatement](CuspidalPairEisensteinArchimedeanLocalJacquetStatement.md).
The reduction does not use the hypothesis \(\operatorname{Re}s_0=0\) or the unitarity of the
central characters.

## Provenance

The statement and its proof follow the archimedean part of the proof of Theorem 5.1 in
F. Shahidi, *On certain L-functions*, Amer. J. Math. 103 (1981), pp. 351–352 (PDF pp. 56–57).
There, for a factorizable section, the Fourier coefficient of the Eisenstein series is a product of
local Whittaker functions; at an archimedean place the local integral converges absolutely for
\(\operatorname{Re}s\) large, agrees there with the induced Whittaker functional, and a local vector
with nonzero value at the identity can be chosen. The analytic continuation and nondegeneracy of
that functional are Proposition 3.2, p. 333 (PDF p. 38), of the same paper. The Lean proof takes
the product over the archimedean places of the number field in the reduction and proves the local
assertions for arbitrary rank-correct parameters in the two local modules, whose pages give their
own sources and routes.
