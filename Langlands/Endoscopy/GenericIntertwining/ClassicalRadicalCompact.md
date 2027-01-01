# Compact containment for the classical standard radicals

`ClassicalRadicalCompactStatement` asserts that every compact subset of a standard unipotent radical $N$ is contained in a compact subgroup of $N$. This is the condition `Jacquet.Localization.IsLimitOfCompactSubgroups` for the topology on the matrix model.

The four clauses cover the following groups over a $p$-adic field $F$.

* The split symplectic and odd special orthogonal groups with the cut parabolics of `SplitBC`.
* The quasi-split even special orthogonal groups with all standard flags, including the wing flags when present.
* The quasi-split unitary groups with the cut parabolics over a quadratic extension $E/F$. The field universes are independent.
* The full even orthogonal groups with all standard flags, using `fullParabolic` for any proof of `FullParabolicStatement`. Here the radical uses `stableFlag` as in `fullN`.

This is a derived matrix-group fact. The general linear result `unipotentSubgroup_isLimitOfCompactSubgroups` passes through conjugation and intersection with a closed matrix subgroup. It supplies the radical hypothesis for the argument in `HeightExtension.vanish`, where continuous integer-valued characters must vanish on unipotent elements.
