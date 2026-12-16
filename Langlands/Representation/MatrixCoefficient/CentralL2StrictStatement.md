# Strict inclusion in locally constant central L²

`Langlands.Renard.CompactRepresentation.CentralL2StrictStatement` states a
counterexample to the literal reading of the Remark in David Renard,
*Représentations des groupes réductifs p-adiques*, French edition of
9 July 2026, IV.3.1, printed p. 99 (PDF p. 105). See II.1.2, printed p. 30
(PDF p. 36), for local constancy and the Chapter IV opening, printed p. 87
(PDF p. 93), for the general totally disconnected group setting. IV.2.2,
printed p. 97 (PDF p. 103), requires smoothness in the definition of a
unitary representation used in the chapter. The registered source is
`renard-2026-representations-groupes-reductifs-padiques`, SHA256
`7b539996793b7c3620e72e1e389588eb42d1a8e91d6f68b2eead5c2e2ffc182c`.

## The proposed example

The construction below is derived from the distinction between local constancy
and a common stabilizer. Let `D` be the infinite dihedral group, `H` the
dihedral group of order six, both discrete, and `G = D × H^ℕ` with the
product topology. The proposition includes local compactness, separation,
total disconnectedness and the existence of bi-invariant Borel Haar measures
on `G` and its actual quotient by the full centre. It uses the trivial central
character. The group and quotient are in `Type 0`.

For a bijection `e : D ≃ ℕ`, the function is

\[
 f(d,k) = 2^{-e(d)}\,\mathbf{1}_{\{k(e(d))=1\}}.
\]

On each discrete slice only one coordinate matters. The coefficients have
summable squares, yet the coordinate being tested ranges over all of `ℕ`.
The statement asks for `e` and an element of the literal space with exactly
these values, having no uniform open right stabilizer and lying outside the
image of `centralL2ToLocallyConstant`. For every smooth representative the
descended norm of the difference fails to vanish almost everywhere.

The last clauses use a dense equivariant isometry in the sense of
[IsCentralL2Realization](CentralL2ComparisonStatement.md). They require the
function’s image to be nonsmooth and the smooth vectors in the published
completion to form a proper submodule of the image of the literal space.
Thus the issue concerns functions already locally constant before completion,
beyond the general observation about continuous Hilbert representations in
IV.2.2. The smooth formulation of IV.3.1 remains unchanged.
