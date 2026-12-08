# The long intertwining integral at the long Weyl element

For continuous characters \(\chi_0,\dots,\chi_m\) of \(\mathbb C^\times\) with
`IsKPComplexExceptional m n` and \(0<n\), this module identifies the value at \(w_0\) =
`weylLong (m + 1) ℂ` of the long intertwining integral (for the measure
`entryHaar lebesgueHaar (m + 1)`) with the Jacquet functional \(\Lambda_{m+1}\) =
`ComplexJacquetDual.jacquet (m + 1)` computed in stages along maximal parabolic subgroups, and
deduces from the Library's nonvanishing of \(\Lambda\) that the long intertwining integral is
nonzero on some \(U(m+1)\)-finite vector. This is the input for the irreducibility argument of
`KPComplexLongIntertwiningInjective` (Kazhdan–Patterson, *Metaplectic forms*, Theorem I.6.4(c),
complex case).

## Results

- `rowMeasure_lebesgueHaar`: `rowMeasure lebesgueHaar m` is the volume on \(\mathbb C^m\).
- `groupTranspose_unipotentProduct`: the transpose of the product `unipotentProduct (u, v)`
  (upper unipotent \(u\) of size \(m\) in the upper left corner, last column \(v\)) is
  `chartGL v * iotaGL (groupTranspose u)`.
- `jacquet_eq_integral`: for every \(n\) and every \(F\colon GL_n(\mathbb C)\to\mathbb C\) such that
  \(u\mapsto F(u^{\mathsf T})\) is integrable for `entryHaar lebesgueHaar n`,
  \(\Lambda_n F=\int F(u^{\mathsf T})\,du\). The proof is by induction on \(n\): for \(n=0\) the
  measure has mass one; in the step, `unipotentProductMeasure_entryHaar` splits the measure into the
  product of the measure of size \(m\) and the volume on the last column, Fubini
  (`integral_unipotentProductMeasure`) splits the integral, the inner integral over the last
  column is `jacquetStep`, and the induction hypothesis (applied to the integrable inner function)
  finishes.
- `weylLong_mul_transposeReflection`: \(w_0\,\tau(u)\,w_0 = u^{\mathsf T}\), where \(\tau\) =
  `transposeReflection` is the measure-preserving map \(u\mapsto w_0\,u^{\mathsf T}\,w_0\) of the
  upper unipotent group (in the Library it is `Whittaker.reflectedUnipotent` applied to \(u^{-1}\);
  the two inverse-transposes cancel).
- `longIntertwining_weylLong`: `kpComplexLongIntertwiningIntegral (entryHaar lebesgueHaar (m + 1)) f w₀`
  \(=\int f(u^{\mathsf T})\,du\), by the change of variables \(u\mapsto\tau(u)\)
  (`measurePreserving_transposeReflection`) and \(w_0^{-1}=w_0\).
- `integrable_groupTranspose`: for \(f\) in `principalSeries ℂ (m + 1) χ`, \(u\mapsto f(u^{\mathsf T})\)
  is integrable; it is the integrand of the long intertwining integral at \(w_0\) after the same
  change of variables, integrable by `integrable_longIntertwining`.
- `longIntertwining_weylLong_eq_jacquet`: the value at \(w_0\) of the long intertwining integral of
  such \(f\) is `jacquet (m + 1) f`.
- `exists_kFinite_longIntertwining_ne_zero`: some \(U(m+1)\)-finite vector \(f\) of
  `complexStandardModule (m + 1) (exceptionalData m χ hχ)` has nonzero long intertwining integral at
  \(w_0\). The exponents of `exceptionalData` are strictly dominant
  (`isStrictlyDominant_exponent`), and the Library's `ComplexJacquetNonvanishing.exists_jacquet_ne_zero`
  gives a \(U(m+1)\)-finite vector with \(\Lambda_{m+1}f\ne0\).
