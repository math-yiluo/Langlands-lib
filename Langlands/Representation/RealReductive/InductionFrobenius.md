# Frobenius reciprocity bound for normalized parabolic induction

Let \(R\) be a linear real reductive group with group \(G\) and maximal compact subgroup
\(K\) (`R.maximalCompact`, with normalized Haar measure `R.maximalCompactHaar`). Let \(P\)
be a parabolic pair with \(M=\) `P.zeroLeviSubgroup`, and \(\sigma\) a Hilbert representation
of \(M\). For \(\nu\in\mathfrak a^*_{\mathbb C}\) (`P.ComplexDual`), \(\pi_\nu=\)
`P.normalizedInduction σ ν` is the normalized induced representation
\(\operatorname{Ind}_{MAN}^G(\sigma\otimes e^\nu\otimes1)\). Its space,
`P.normalizedInductionSpace σ ν`, is a closed subspace of \(L^2(K,\sigma.\mathrm{Space})\). The
Library shows that it lies in the compact picture `P.normalizedInductionCompact σ`
(`normalizedInductionSpace_le_compact`): the classes \(f\) with \(f(km)=\sigma(m)^{-1}f(k)\)
for \(m\in K\cap M\).

This module proves, for every \(\nu\), every \(\sigma\) (unitary or not) and every
continuous matrix representation \(\tau\) of \(K\),
\[
  \dim\operatorname{Hom}_K(\tau,\pi_\nu)\le\dim\operatorname{Hom}_{K\cap M}(\tau|_{K\cap M},\sigma).
\]
It deduces that admissibility and linear \(K\)-type multiplicity bounds pass from \(\sigma\)
to \(\pi_\nu\). This is the argument of Knapp, *Representation Theory of Semisimple Groups*
(1986), proof of Proposition 8.4 and Remark (1) after it, printed pp. 207–208. There,
\(U(S,\sigma,\nu)|_K\) is identified with \(\operatorname{ind}_{K\cap M}^K\sigma\) and Frobenius
reciprocity is applied. Only the inequality is needed, so the module uses an explicit
injection and not the identification.

## Construction

- `zeroLeviCompactInclusion`: the inclusion \(K\cap M\to K\) as a continuous monoid
  homomorphism. The maximal compact subgroup of `P.zeroLevi` is \(K\cap M\) by
  `zeroLevi_maximalCompact`.
- `coeFn_normalizedInductionRep_maximalCompact`: for \(k\in K\), \(\pi_\nu(k)\) is left
  translation \(f\mapsto f(k^{-1}\,\cdot)\) on \(L^2\) classes, for every \(\nu\). Both sides are
  continuous in \(f\), and they agree on the dense image of the smooth vectors
  (`denseRange_normalizedInductionEmbed`), where \(\pi_\nu(k)\) is the translation
  `normalizedInductionTranslation`.
- For a linear map \(T\colon\mathbb C^d\to\) `P.normalizedInductionSpace σ ν`,
  `intertwinerFamily T j` is \(f_j=T(e_j)\in L^2(K,\sigma.\mathrm{Space})\). Then
  \(T(x)=\sum_j x_jf_j\) (`coe_apply_eq_sum_intertwinerFamily`), and each \(f_j\) lies in the
  compact picture (`intertwinerFamily_mem_compact`).
- `intertwinerFamily_equivariant`: if \(T\) is a \(K\)-intertwiner from \(\tau\), then
  \(\sum_j(\tau(k)x)_jf_j=\sum_jx_jf_j(k^{-1}\,\cdot)\) almost everywhere.
- `intertwinerFamily_mul_inv`: \(f_j(y\,m^{-1})=\sigma(m)f_j(y)\) almost everywhere, for
  \(m\in K\cap M\). This is the compact-picture covariance applied to \(m^{-1}\).

## Main results

- `compactFrobenius σ ν τ hτ`: the linear map
  \[
    \operatorname{Hom}_K(\tau,\pi_\nu)\to\operatorname{Hom}_{K\cap M}(\tau|_{K\cap M},\sigma),\qquad
    T\longmapsto\Bigl(x\mapsto\int_K\sum_j(\tau(k)x)_j\,T(e_j)(k)\,dk\Bigr).
  \]
  This is `CompactFrobenius.frobenius` (module `CompactFrobeniusTransform`) of the family
  \(f_j=T(e_j)\). By `CompactFrobenius.frobenius_mulVec` and `intertwinerFamily_mul_inv`, the
  image is a \(K\cap M\)-intertwiner. The intertwiner spaces are the Library's `intertwiners`,
  for `(P.normalizedInduction σ ν).action` with \(K\), and for `σ.action` with
  `P.zeroLevi.maximalCompact` and `τ.comp P.zeroLeviCompactInclusion`.
- `compactFrobenius_injective`: if the transform of \(T\) vanishes, then every \(f_j\) vanishes
  by `CompactFrobenius.eq_zero_of_frobenius_eq_zero` and `intertwinerFamily_equivariant`.
  Hence \(T=0\).
- `finiteDimensional_intertwiners_normalizedInduction`: if
  \(\operatorname{Hom}_{K\cap M}(\tau|_{K\cap M},\sigma)\) is finite-dimensional, so is
  \(\operatorname{Hom}_K(\tau,\pi_\nu)\), and its dimension is at most that of the former.
- `isAdmissible_normalizedInduction`: if \(\sigma\) is admissible for \(K\cap M\), then
  \(\pi_\nu\) is admissible for \(K\), for every \(\nu\).
- `hasKTypeMultiplicityBound_normalizedInduction`: if
  `HasKTypeMultiplicityBound P.zeroLevi σ C` holds, then
  `HasKTypeMultiplicityBound R (P.normalizedInduction σ ν) C` holds, with the same \(C\), for
  every \(\nu\). The restriction \(\tau|_{K\cap M}\) of an irreducible \(K\)-type may be
  reducible. `intertwiners_bound_of_irreducible` (module `IntertwinerMultiplicity`) extends
  the bound for \(\sigma\) to all continuous \(K\cap M\)-types, giving
  \(\dim\operatorname{Hom}_{K\cap M}(\tau|_{K\cap M},\sigma)\le C\dim\tau\).
- `isAdmissible_normalizedInduction_of_isIrreducible`: for irreducible unitary \(\sigma\),
  \(\pi_\nu\) is admissible for every \(\nu\). Here the admissibility of \(\sigma\) is
  `RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary` for `P.zeroLevi`.
- `inductionKTypeTransferStatement` proves `InductionKTypeTransferStatement` by combining
  `isAdmissible_normalizedInduction` and `hasKTypeMultiplicityBound_normalizedInduction`.
- `inductionTypeBound_of_irreducibleUnitaryMultiplicity`: assume
  `IrreducibleUnitaryMultiplicityStatement` (admissibility and a linear multiplicity bound for
  every irreducible unitary Hilbert representation of every linear real reductive group).
  Then for irreducible unitary \(\sigma\) there is one constant \(C\) such that every
  \(\pi_\nu\) is admissible and satisfies `HasKTypeMultiplicityBound R (P.normalizedInduction σ ν) C`.
  This is clause (c) of `InductionBasicStatement`. Apply the assumed statement to `P.zeroLevi`
  and \(\sigma\), then the two transfer results. This file uses
  `IrreducibleUnitaryMultiplicityStatement` only as this hypothesis.
