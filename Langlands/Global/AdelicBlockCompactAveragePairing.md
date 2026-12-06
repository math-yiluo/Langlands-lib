# Compact averaging in a block Levi pairing

Let \(K\) be the standard adelic compact subgroup of \(\mathrm{GL}_n\), let
\(H=P(\mathbb A_F)\cap K\) for the standard block parabolic \(P\), and let
\(Q=M(F)\backslash M(\mathbb A_F)^1\) for its Levi \(M\). Give \(H\) and \(K\)
Haar probability and give \(Q\) its norm-one rational quotient Haar measure.
Write \(\kappa(h)\) for inclusion into \(K\) and \(\ell(h)\) for the Levi
projection of \(h\) in \(M(\mathbb A_F)^1\).

`BlockCompactAveragePairingStatement` concerns a test \(b(k,q)=a(k)v(q)\),
where the Levi function \(v\) is rationally left invariant. Suppose the
function \(f\) paired with \(b\) satisfies
\(f(\kappa(h)k,q)=f(k,q\ell(h))\) for every \(h,k,q\).
If \(\overline{b}f\) is integrable on \(K\times Q\), replacing \(b\) by the
slice defined by `compactAverageSlice` preserves integrability and the value
of the pairing.

The compact projection is norm one because each block determinant norm is
trivial on the standard compact subgroup of that block. Left Haar
invariance on \(K\) and right invariance of the norm-one quotient measure
make \((k,q)\mapsto(\kappa(h)k,q\ell(h)^{-1})\) measure preserving. The
covariance equation makes \(f\) invariant under this map. The theorem
`blockCompactAveragePairing` applies `probabilityAveragePairing` to this
continuous family of transformations. Rational left invariance identifies
the quotient evaluations with the evaluations on representatives used by
`compactAverageSlice`.
