# Phase-twisted open-cell integrals of complex standard modules

Let \(N\) be the upper unipotent group of \(\mathrm{GL}_{r+1}(\mathbb C)\), \(w_0=\) `weylLong (r + 1) ℂ`,
\(K=\mathrm U(r+1)\) (`unitaryCompact ℂ (r + 1)`), and \(\nu\) an additive Haar measure on \(\mathbb C\)
with entry-product measure `entryHaar ν (r + 1)` on \(N\). A `UnipotentPhase r` is a continuous
function \(\theta:N\to\mathbb C\) with \(|\theta|=1\). For such \(\theta\),
`phaseIntegral θ ν f g` is
\[\int_N f(w_0ug)\,\theta(u)\,du .\]
The trivial phase gives the long intertwining integral; the conjugate of a Whittaker character
gives the Jacquet integral.

For a list `ds` of `ComplexCharacterData` whose exponents are strictly dominant
(`IsStrictlyDominant (complexPositionExponent ds) r`) and \(f\) in the standard module
`complexStandardModule (r + 1) ds`:

- `contMDiff_phaseIntegral`: \(g\mapsto\) `phaseIntegral θ ν f g` is smooth on
  \(\mathrm{GL}_{r+1}(\mathbb C)\);
- `exists_norm_phaseIntegral_le`: there is \(C\ge0\), depending on `ds`, \(\theta\) and \(\nu\) but not on
  \(f\), such that \(|\)`phaseIntegral θ ν f g`\(|\le CB\) whenever \(|f(kg)|\le B\) for all \(k\in K\).

**Proof.** Write the Iwasawa decomposition \(x=n\,\exp(\alpha(x))\,k(x)\) (`npart`, `alpha`,
`kpart` from `ComplexLocalIwasawa`). Covariance of \(f\) gives \(f(xg)=\beta(x)\,f(k(x)g)\), where
\(\beta(x)\) is the normalized character at the torus part (`apply_mul_eq_borelScalar`). Then
\[\textstyle\int_N f(w_0ug)\theta(u)\,du=\int_{K\times S^1}z\,f(kg)\,d\lambda(k,z),\]
where \(\lambda\) is the image of \(|\beta(w_0u)\theta(u)|\,du\) under
\(u\mapsto(k(w_0u),\ \beta(w_0u)\theta(u)/|\beta(w_0u)\theta(u)|)\) (`openCellIntegral_compact`). The
measure \(\lambda\) is finite. Indeed \(|\beta(w_0u)|\) is the value at \(w_0u\) of the spherical
vector with the real parts of the exponents (`norm_borelScalar_eq`), which is integrable by the
Library's `complexJacquetOpenCellConvergence`. The bound follows with
\(C=\lambda(K\times S^1)\). Smoothness follows from the integral over the compact parameter space
\(K\times S^1\): extend \(f\) smoothly to invertible matrices (`unitsExtension`) and apply the
Library's `compactLinearParameterIntegral` to \(x\mapsto\int z\,\tilde f(kx)\,d\lambda\).

The smoothness argument is that of the Library module `ComplexJacquetChamberSmooth` for the
Jacquet integral, with the Whittaker character there replaced by an arbitrary phase \(\theta\).
