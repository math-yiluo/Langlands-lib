# Testing deformation in a fixed compact picture

`Langlands.Endoscopy.CoTempered.OrderedCompactStatement` gives a criterion
for `OrderedCoefficients.Varies` in the comparison of the two operators
in AGIKMS Proposition B.3.2. It is a derived result about admissible
representations, phrased for an open subgroup as in a compact realization
of induction.

Let \(X,Y\) be smooth complex representations and \(f,k:X\to Y\) equivariant
maps. Assume \(Y\) is admissible and \(k\) is bijective. Let \(\rho_z,\sigma_z\)
be actions on these same vector spaces for \(z\in\mathbb C\), specializing
to \(X,Y\) at zero. On some open subgroup \(K\) both actions are independent
of \(z\). Assume \(\rho_z\) is irreducible at parameters accumulating at
zero in the punctured plane.

Choose a set \(S\) of linear functionals separating points of \(Y\).
`OrderedCompact.Tested` for a map requires a family of linear maps \(T_z\)
through that map at zero, intertwining the two actions near zero, with
\(z\mapsto\phi(T_z x)\) continuous at zero for each \(x\in X\) and
\(\phi\in S\). If both \(f\) and \(k\) pass this test, `Varies` holds.
In particular the conclusion provides families with continuity tested
against **every** algebraic linear functional, and simultaneous generic
irreducibility. The criterion leaves the construction of the actions and
the tested families to the application.
