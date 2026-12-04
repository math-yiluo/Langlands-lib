# Reduction to a ramified congruence comparison

Let \(K=F^{\mathrm{ur}}\to K'=L^{\mathrm{ur}}\) be an algebra map of maximal
unramified fields, \(H\) an affine group over \(K\), \(B,B'\) building data
for \(H\) and \(C,C'\) building data for \(H_{K'}\).
`IsRamifiedComparisonLift φ ψ` says that a comparison \(\varphi\) at depths
\(r\le s\) for \(B\) at \(x\) lifts to a comparison \(\psi\) at depths
\(n\le m\) for \(C\) at \(y\). The preimages under rational extension of the
upper depth-\(n\) and depth-\(m\) groups are the lower depth-\(r\) and
depth-\(s\) groups. The preimages under `GenericLie.baseChangeMap` of the
upper Lie lattices are the lower ones. And \(\varphi,\psi\) commute on
representatives.

`equivariance_of_ramifiedComparisonLifts` takes as an explicit premise
`UnramifiedMoyPrasadCongruenceEquivarianceStatement`, the equivariance of
congruence comparisons. Assume that the base change of an automorphism
\(\theta\) of \(H\) maps \(y\) to \(y'\) in the sense of
`AutomorphismMapsPoint`, and that \(n\le m\) lie in
`MoyPrasadCongruenceRange`. Assume \(\psi,\psi'\) are congruence comparisons
and \(\varphi,\varphi'\) lift to them. Then \(\theta\) carries the lower depth
groups and Lie lattices at \(x\) onto those at \(x'\) at both depths, and
\(\varphi,\varphi'\) commute with \(\theta\) and its differential on
representatives. These are the conclusions of
`UnramifiedMoyPrasadProductEquivarianceStatement`.

The proof applies the congruence statement upstairs. The point and
tangent extensions commute with the scalar extension of the automorphism
(`rationalExtend_map`, `Lie.kernelFieldExtension_target`). Exact transport of both depth groups and both
Lie lattices follows from their preimage identifications through
`Subgroup.map_eq_of_lifted_square` and its additive form. Equality
of the resulting upper Lie classes descends by
`MoyPrasadHom.Commutes.of_lifted_square`, because the lower
denominator is the preimage of the upper denominator.

The congruence comparison is the one in Kaletha–Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), Theorem 13.5.1 under
alternative (2). The registered text is
`kaletha-prasad-2023-bruhat-tits-new-approach` with SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The reduction is the representative form of descent through
injective comparison of Lie quotients.
