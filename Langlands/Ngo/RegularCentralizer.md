# Centralizers on the Lie scheme and on the parameter scheme

For an affine group scheme \(G\) over an affine base, take an action
\(b\) on `Lie.vectorScheme G`. The intended action satisfies
`Lie.RepresentsAdjoint G b`. For this action `universalCentralizer b`
is Ngô's \(I\) on the Lie scheme. The stabilizer construction pulls
the graph \((g,x)\mapsto(gx,x)\) back along the diagonal, so it
records centralization on scheme-valued points. The map
`universalCentralizerInclusion` remembers the group element over \(x\).

Given a parameter scheme \(C\) and a map \(\epsilon:C\to\mathfrak g\),
`regularCentralizer b ε` is the group scheme \(\epsilon^* I\) over \(C\).
The morphism `regularCentralizerInclusion` takes values in \(G_C\) via
the comparison of iterated pullbacks. For the adjoint action and a
Kostant section of the characteristic map, this is the construction
of \(J\) in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§2.1, pp. 29–30.

These definitions take the action and the map as parameters. They also
make sense for other actions and maps. The adjoint formula, the section
properties, smoothness and commutativity are separate mathematical
conditions or conclusions.
