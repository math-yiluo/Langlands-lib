# Comparing the exceptional kernels on compact-finite sections

This is the global constant-term argument for the exceptional residues of Kazhdan
and Patterson, *Metaplectic forms*, §II.1, p. 114 and the proof of Theorem II.2.1,
p. 118. It adapts `KPExceptionalGlobalKernelReduction` to the compact-finite domain.
For every exceptional character use the set \(S\) of `kpEisensteinSections` finite
under the archimedean compact subgroup, as in `KPExceptionalGlobalKernelKFiniteStatement`.
The chamber identities, meromorphy and residue conditions all use this same set.

## Implications

`kpExceptionalGlobalKernelKFiniteFromInputs` proves
`KPExceptionalGlobalKernelKFiniteFromInputs`. The following six hypotheses imply
`KPExceptionalGlobalKernelKFiniteStatement` for the Hilbert-symbol cover.

1. `KPEisensteinUniformHolomorphyKFiniteStatement`
2. `KPContinuedConstantTermKFiniteStatement`
3. `KPNormalizedIntertwiningHolomorphyKFiniteStatement`
4. `KPExceptionalResidueKFiniteStatement`
5. `KPEisensteinLocalRegularizationKFiniteStatement`
6. `KPEisensteinConstantTermDetectionKFiniteStatement`

The first four are specialized to the cover in the conclusion. The last two take
both the number field and the coefficient group in universe `u`. This gives the
hypotheses of `kpExceptionalGlobalKernelKFiniteReduction`, which proves
`KPExceptionalGlobalKernelKFiniteReduction` for a given restricted product cover
with finite coefficient group in universe `w`, compact additive adele quotient,
and covolume-one additive Haar measure. There the first four inputs are the
corresponding properties on the given cover, and the last two use universes `u, w`.

## Proof on the given cover

Separate the two sets of chamber and meromorphy hypotheses.
`kpExceptionalLongIntertwiningLimitKFinite` gives existence of the normalized long
operator. For any residues \(\theta,\widetilde I\) of the Eisenstein and long families,
`kpExceptionalConstantTermIdentityKFinite` gives
\((\theta f)_B=\widetilde I f\) for \(f\in S\). Both use Tate's normalization. The
factor \(\pi^{-r_2r(r-1)/2}\) converting to p. 114 is common and nonzero, with
\(r_2\) the number of complex places (see `KPExceptionalResidueStatement`).

If \(R(h)f\in S\), apply this identity to both sections. Equivariance of \(\theta\)
from the fourth hypothesis and `borelConstantTerm_rightTranslation` give
\(\widetilde I(R(h)f)=R(h)(\widetilde I f)\). This uses no stability of \(S\) under
arbitrary right translations. Also, \(\theta f=0\) implies \(\widetilde I f=0\) by
`borelConstantTerm_zero`.

Conversely suppose \(\widetilde I f=0\). Local regularization gives a holomorphic
family \(G\) equal to \(d\,\mathrm{Eis}(\cdot,f)\) on the regular locus near zero,
with the required smoothness of its derivatives. Apply `kpExceptionalResidueJetExpansion`
using uniform holomorphy. For a direction \(e\) and finitely many scalars \(b_i\),
\[
 \theta f(g)=\sum_{i<N} b_i\,\operatorname{lineJet}(G,0,e,i)(g).
\]
Continuity and rational invariance of the jets allow `borelConstantTerm_sum_mul`
to move the sum through the constant term using a continuous compatible lift. The
sum of the constant terms with coefficients \(b_i\) is therefore zero. The sixth
hypothesis applies to this very regularization and gives vanishing of the sum of
jets at every \(g\). This proves \(\theta f=0\).
