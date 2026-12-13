# Borel constant term of the exceptional residue on compact-finite sections

`kpExceptionalConstantTermIdentityKFinite` proves `KPExceptionalConstantTermIdentityKFinite`,
a conditional version of the constant-term formula in Kazhdan and Patterson,
*Metaplectic forms*, §II.1, p. 114. The proof follows `KPExceptionalConstantTermIdentity`
with the continuation hypotheses restricted to the same sections as the conclusion.

## Statement

On the restricted product cover with rational splitting and compact additive adele
quotient, use the data of `KPExceptionalGlobalKernelKFiniteProperties` and a
covolume-one additive Haar measure. Write \(S\) for the Eisenstein sections finite
under the archimedean compact subgroup (`IsInfiniteSubgroupFinite` for
`kpCoverProjection D` and `kpArchimedeanCompact K r`). Assume

* `KPEisensteinUniformHolomorphyKFiniteProperties`,
* `KPContinuedConstantTermKFiniteProperties`, and
* `KPNormalizedIntertwiningHolomorphyKFiniteProperties`.

Fix an exceptional character with exponent and root data, and continuations `Eis`
and `Iw` with the chamber formulas and common meromorphy domain \(U\) on \(S\).
For any residues \(\theta,\widetilde I\) of these two families in the sense of
`IsKPExceptionalResidue` on \(S\),
\[
             (\theta f)_B = \widetilde I f \qquad(f\in S).
\]
Here the subscript denotes `borelConstantTerm` for the specified unipotent lift.
Both residues use Tate's completed functions. Multiplying both by
\(\pi^{-r_2r(r-1)/2}\) gives the normalization of p. 114, where \(r_2\) counts the
complex places, as explained in `KPExceptionalResidueStatement`.

## Proof

Fix \(f\in S\) and a cover element \(g\). The continued constant-term formula gives
intertwining families \(M_w\) on a common regular domain \(D_M\). Uniqueness identifies
the covolume-one Haar measures. On \(D_M\cap U\), the long family equals `Iw` at
\(f,g\) by meromorphic uniqueness. Indeed the chamber is open and nonempty, and there
both formulas for the flat family of \(f\) have the same nonzero height factor.

Take limits at zero through \(D_M\cap U\) where the completed root functions
\(\Lambda_{ij}\) are analytic at both \(z_{ij}=n(\nu_i-\nu_j)\) and \(1+z_{ij}\).
Density makes this filter nontrivial. On it, uniform holomorphy yields locally
uniform convergence of the normalized Eisenstein family. By uniqueness of pointwise
limits its limit is \(\theta f\). Continuity and invariance under the lifted rational
upper unipotent group pass to this limit.

Reindex the Weyl sum by inversion. For each \(w\), divide the term for \(w^{-1}\) by
the product of \(\Lambda_{ij}(z_{ij})\) over its inversions. Normalized intertwining
holomorphy at zero, the analytic reciprocals near one, and continuity of the height
character give a limit for this quotient. The full normalization contributes the
remaining reciprocal factors. Their limits come from analytic representatives near
zero. For a simple root the root character is the norm, so the reciprocal vanishes
at zero. Every permutation except the longest misses a simple inversion.

`kpExceptionalBorelConstantTermLimit` now passes the limit through the constant term
using a continuous compatible Borel lift, and removes all the vanishing terms. The
long term contributes \(\widetilde I f(g)\) since its height factor tends to one.
