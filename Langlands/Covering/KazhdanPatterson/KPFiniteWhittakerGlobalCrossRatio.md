# The cross ratio of the Eisenstein Whittaker coefficient and the complex Jacquet integrals

Over a totally imaginary number field \(K\), consider the number field cover of
\(\mathrm{GL}_r(\mathbb A_K)\) given by `D`, with a finite coefficient group, a splitting
`σ` over \(\mathrm{GL}_r(K)\), a quasicharacter \(\omega\) of `kpPowerCenterPreimage D c` with
real exponent \(l\) (`IsKPEisensteinCharacter`, `IsKPEisensteinExponent`), and continuous
homomorphic sections \(j_v\) at the complex places (`hsec`). Let \(f, f'\) be sections in
`kpEisensteinSections D c σ hOpen hπ hA hσ ω` that factor with the same function \(G\) on
`kpFiniteAdelicCover D` and complex components \(F_v(s_v)\), \(F'_v(s_v)\) taken from flat families
(`IsKPComplexFlatFamily (k v) (Fl v)`, `IsKPComplexFlatFamily (k' v) (Fl' v)`,
`IsKPComplexSectionFactorization`). Let \(F, F'\) be flat Borel families through \(f, f'\).

The module proves `kpBorelWhittakerCoefficient_mul_prod_jacquet_comm`: for \(\nu\) in the range of
absolute convergence `kpEisensteinConvergenceSet l` and every continuous character \(\psi\) of
\(\mathbb A_K\) that is trivial on \(K\), nontrivial, and standard at the complex places
(\(\psi\) restricted to \(K_v \cong \mathbb C\) is `complexStandardCharacter`),
\[
W(E(F\,\nu)) \cdot \prod_v \mathrm{Jac}(F'_v(s_v+\nu)) =
W(E(F'\,\nu)) \cdot \prod_v \mathrm{Jac}(F_v(s_v+\nu)),
\]
where \(W(\varphi)\) is `borelWhittakerCoefficient (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) ψ φ 1`,
\(E\) is `kpEisensteinSeries D σ` and \(\mathrm{Jac}\) is `kpComplexCoordinateJacquetIntegral`.

This is the identity behind the separation of the complex Whittaker factors in Kazhdan and
Patterson, *Metaplectic forms* (Publ. Math. IHES 59, 1984), §II.2, pp. 121–122: there
\(\Psi(\omega, f)\) for \(f = f_{\mathrm f} \otimes \bigotimes_{v\mid\infty} f_v\) is the product of
the finite coefficient \(\Psi_f\) and the archimedean Jacquet integrals, so the quotient of the
global Whittaker coefficient by the product of the complex Jacquet integrals depends only on the
finite part. The identity states this without naming the finite coefficient. It is an internal
step, not a literature statement.

## Proof

Choose a Haar measure \(\mu\) of covolume one on \(\mathbb A_K\) (`exists_isCovolumeOneAdeleHaar`)
and a family `xb` of local cover elements over \(\sigma(w_0)^{-1}\) (`D.coverMap_surjective`).

1. `kpBorelWhittakerCoefficient_kpEisensteinSeries_flatBorelFamily` (unfolding in the range of
   convergence) writes \(W(E(F\,\nu))\) and \(W(E(F'\,\nu))\) as the Jacquet integrals
   \(J(f_\nu)\), \(J(f'_\nu)\) for \(\mu\) (`kpJacquetIntegral … μ ψ (flatBorelFamily … f ν) 1`);
   the flat Borel families are identified with `flatBorelFamily` by
   `IsFlatBorelFamily.eq_flatBorelFamily`.
2. `kpJacquetIntegral_mul_kpPlaceSetSplitIntegral_comm`, with \(c\) the indicator of the
   coordinates integral at every finite place, gives \(J(f_\nu)\,R(F') = R(F)\,J(f'_\nu)\).
3. `kpPlaceSetSplitIntegral_kpArchimedeanJacquetFactor` evaluates
   \(R(F) = C \prod_v \mathrm{Jac}(F_v(s_v+\nu))\) and likewise \(R(F')\), with
   \(C = (c_K^{-1})^{|N|}\), \(c_K\) = `kpSelectedPlaceCovolume K` and \(|N|\) the number of
   inversions of the longest permutation.

Substituting and cancelling \(C \neq 0\) (`mul_left_cancel₀`) gives the identity.
