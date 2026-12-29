# Compact adjunction with both Jacquet identities

Work over a $p$-adic field with irreducible tempered general linear blocks
and a nonzero inducing Whittaker functional. Use a self-dual additive Haar
measure for the chosen character. The source is the standard parabolic
$P$ and the target $Q$ is the pullback of the permuted standard parabolic
by the Weyl lift. The pullback is a choice of coordinates for the integral
of AGIKMS v3 §1.7, pp. 24–25. The comparison with Theorem 1.8.1 uses
the two Jacquet families and the inversion factors of §§2.1–2.4. The
common-Levi adjoint calculation is derived here using `BlockAdjunction`.
For the general framework of adjoints of intertwining operators see
Arthur (2013), §2.3, (2.3.8)–(2.3.10) and Proposition 2.3.1.

Write $s^*=-\bar s$, $C(s)$ for `gammaProduct`, $J(s)$ for `direct` and
$J'(s^*)$ for `opposite`, which already accounts for the signed return.
Put $D_s=C(s)J(s)$ and $E_s=\overline{C(s)}J'(s^*)$. Use $\Lambda_s$
for the source Jacquet functional and $\Lambda'_s$ for `targetJacquet`,
which includes the change into the permuted model.

`BalancedAt` records the paired measured integrals before scaling, compact
adjunction of $D_s,E_s$ for every invariant positive form at zero and
s-finite left invariant ambient measure finite on compact sets, and
$$
 \Lambda'_s(D_s f)=\Lambda_s(f),\qquad
 \Lambda_{s^*}(E_s g)=\Lambda'_{s^*}(g).
$$
`IsCompactAdjoint.scale` pulls the conjugated scalar out of both integrals
using conjugate linearity on the left and linearity on the right.
`balanced_chamber` takes the maximum of three bounds, for `paired_in_chamber`,
`gamma_direct` and `reflected_coefficient`. The second identity depends on
cancellation of the return sign in `BlockReflected`.

`exists_balanced` constructs the operators and both Jacquet families,
proves unitarizability of the untwisted inducing action, and gives these
conclusions on a punctured neighborhood of a point on **each** positive
line. Such a direction is supplied by `descending_positive`. At zero the
same data give the bijective `jacquetValue` and its literal Jacquet identity
in the two standard pictures. The zero assertion uses `BlockJacquetCocycle`.
The chamber assertion does not require convergence of either integral at zero.
