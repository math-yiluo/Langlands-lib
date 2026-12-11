# Normalized induction for equal split parts and nilradicals

Two parabolic pairs of the same real reductive group with equal split
parts \(\mathfrak a\) have the same zero Levi subgroup \(M\).
`sameSplitParameter` and `sameLeviCoefficient` read the same exponent
and coefficient action on these identified domains.

If the nilradicals also agree, their exponentials generate the same
subgroup \(N\). The normalization exponents agree because
\(2\rho(X)=\operatorname{tr}(\operatorname{ad}X|_{\mathfrak n})\) for every
\(X\in\mathfrak a\). Thus the smooth functions satisfying the
\(MAN\) covariance equation coincide. The compact-picture norm is
the same \(L^2(K)\) norm on their restrictions, so
`normalizedInductionCongr` identifies their closures isometrically.
`normalizedInductionCongr_intertwines` proves that this isometry
intertwines the group actions by comparing left translation on the
dense smooth subspaces.

The comparison follows from the covariance and compact-picture norm in
Knapp, *Representation Theory of Semisimple Groups* (1986),
Chapter VII, §1, equation (7.2).
