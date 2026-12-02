# A contraction basis for the parabolic attached to an idempotent

The module proves `IdempotentParabolic.hasIwahoriContractionBasis` for the
upper unipotent subgroup, diagonal Levi, and opposite unipotent subgroup attached
to an idempotent \(e\) in a finite-dimensional algebra \(B\) over a nonarchimedean
local field \(F\). The algebra carries its \(F\)-module topology. The subgroup
identities `upperCornerUnits_eq_upperGroup` and `leviUnits_eq_leviGroup` identify
the corner subgroups with the Peirce block subgroups. The diagonal and upper
unipotent subgroups lie in `parabolicUnits F he`.

The unit value map embeds \(B^\times\) as an open subspace of \(B\). Finite-dimensional
coordinates give Hausdorffness and total disconnectedness, and local compactness
gives an open subgroup basis by van Dantzig's theorem.

The local Gauss factorization gives continuous opposite, diagonal, and upper
factors near \(1\). Factorization is unique because the opposite unipotent
subgroup meets the parabolic trivially and multiplication identifies the
parabolic with the product of its diagonal and upper factors. Thus the local
factors take the value \(1\) at \(1\) and can be kept in prescribed neighborhoods
of \(1\).

Choose \(t\in F^\times\) with \(t^n\to 0\). The unit \(g=te+(1-e)\) centralizes
the Levi. Peirce multiplication gives \(g^n(1+x)g^{-n}=1+t^n x\) in the upper
corner and \(g^{-n}(1+y)g^n=1+t^n y\) in the opposite corner. Continuity of
scalar multiplication and a finite subcover of each compact set give uniform
contraction on compact sets. The general construction
`Jacquet.hasOppositeIwahoriContractionBasis_of_contraction` now supplies the
basis, whose opposite-to-upper order can be reversed by inversion.

This construction specializes the abstract Iwahori basis theorem using
`idempotentLocalGaussFactorization` and the Peirce conjugation formulas in
`Langlands.BushnellKutzko.IdempotentIwahoriFactorization`.
