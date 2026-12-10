# Unitarity of normalized parabolic induction

This module proves `InductionUnitaryStatement`
(`Langlands.RealReductive.inductionUnitaryStatement`). Let \(R\) be a linear
real reductive group of inner type with group \(G\) and maximal compact
subgroup \(K\), let \(P\) be a parabolic pair with Langlands decomposition
\(MAN\), let \(\sigma\) be a unitary Hilbert representation of \(M\), and let
\(\nu\in\mathfrak a_{\mathbb C}^*\) satisfy \(\operatorname{Re}\nu(H)=0\) for all
\(H\in\mathfrak a\). Then every \(g\in G\) acts on the space of
`P.normalizedInduction σ ν` preserving the inner product
(`ParabolicPair.isUnitary_normalizedInduction`).

The source is Knapp, *Representation Theory of Semisimple Groups* (1986),
§VII.2, property (1) and its proof, printed pp. 169–170. The Lean proof follows
the same idea: unimodularity of \(G\), the decomposition \(G=MAN\cdot K\), and
the modular function \(m\exp(H)n\mapsto e^{2\rho(H)}\) of \(MAN\).

## Setting in the Library

The space of `P.normalizedInduction σ ν` is the closure in
\(L^2(K,\sigma)\), for the normalized Haar measure `R.maximalCompactHaar`, of
the restrictions to \(K\) of the smooth vectors
`P.normalizedInductionSmooth σ ν`. These are continuous \(F:G\to\sigma\) with
\[
  F(gs)=\texttt{inducingRep}(s^{-1})\,F(g),\qquad s\in MAN,
\]
where `inducingRep` is \(\sigma\otimes e^{\nu+\rho}\otimes 1\)
(`apply_mul_inducing_of_mem_normalizedInductionSmooth` in
`InductionExtension`). \(G\) acts on smooth vectors by left translation
(`normalizedInductionTranslation`), and the action on the Hilbert space
extends it (`normalizedInduction_action_embed`).

## Proof

- `RealReductiveGroup.isInvInvariant_maximalCompactHaar`: the normalized Haar
  measure of \(K\) is invariant under inversion. On a compact group the
  inverse of a Haar measure is again left invariant with the same total mass
  \(1\).
- `ParabolicPair.norm_inducingRep_apply`: for unitary \(\sigma\) and imaginary
  \(\nu\),
  \(\|\texttt{inducingRep}(s)x\|=e^{\rho(H)}\|x\|\) for
  \(s=m\exp(H)n\), where \(H\) is the \(\mathfrak a\)-coordinate of the
  \(Z_G(A)\)-component of \(s\). The scalar \(e^{(\nu+\rho)(H)}\) has absolute
  value \(e^{\rho(H)}\), and \(\sigma(m)\) is an isometry.
- `ParabolicPair.lintegral_enorm_rpow_mul_left`: for a smooth vector \(F\)
  and \(g\in G\),
  \[
    \int_K\|F(gk)\|^2\,dk=\int_K\|F(k)\|^2\,dk.
  \]
  Put \(\psi(y)=\|F(y^{-1})\|^2\). The covariance of \(F\) and the previous
  item give \(\psi(sy)=e^{2\rho(H)}\psi(y)=\Delta_{MAN}(s)\,\psi(y)\) for
  \(s\in MAN\). Here \(\Delta_{MAN}\) is the modular character of \(MAN\),
  computed in `ParabolicPair.modularCharacter_inducingSubgroup` (module
  `ParabolicModularCharacter`). The group \(G\) is unimodular because \(R\) is
  of inner type (`RealReductiveGroup.modularCharacter_eq_one`), so its Haar
  measure is right invariant. \(MAN\) is closed (`isClosed_inducingSubgroup`),
  and \(G=MAN\cdot K\) by `exists_compact_mul_inducing`. The right translation
  theorem `CompactFactorization.lintegral_compact_mul_right_of_modular_hom`
  (module `CompactFactorizationRightModular`) gives
  \(\int_K\psi(kg^{-1})\,dk=\int_K\psi(k)\,dk\). Substituting \(k\mapsto k^{-1}\)
  with the inversion invariance of the Haar measure of \(K\) turns both
  sides into the two integrals above.
- `ParabolicPair.norm_normalizedInductionEmbed_translation`: hence left
  translation preserves the \(L^2(K)\)-norm of the image of each smooth
  vector.
- `ParabolicPair.isUnitary_normalizedInduction`: the images of the smooth
  vectors are dense (`denseRange_normalizedInductionEmbed`), and both sides of
  \(\|\pi(g)x\|=\|x\|\) are continuous in \(x\), so \(\pi(g)\) is a linear
  isometry. A linear isometry of a complex inner product space preserves
  inner products (polarization, Mathlib's `LinearIsometry.inner_map_map`).

Knapp states the result for a linear connected reductive group and an
irreducible unitary \(\sigma\). Neither connectedness nor irreducibility
enters the argument, which needs only unimodularity of \(G\); the Library
statement assumes inner type, which gives unimodularity.
