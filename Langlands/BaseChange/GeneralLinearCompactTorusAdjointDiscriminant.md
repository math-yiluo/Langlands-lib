# Projected adjoint minors on compact sets of torus points

Let `F` be a nonarchimedean local field. For a compact subset of a fixed
rational maximal torus of `GL_n(F)` and a compact set of conjugators,
`GeneralLinearCompactTorusAdjointDiscriminantStatement` gives a constant
`C > 0`. At each pair of a torus point `t` and a conjugator `k`, the
adjoint defect of `k⁻¹tk` projected to the strictly lower matrix entries
has a maximal coordinate minor `M` satisfying `√|D(t)| ≤ C |det M|`.
The absolute value is residue-normalized.

Choose a regular semisimple element whose centralizer is the given
torus. The proof diagonalizes that element over its finite splitting
field by squarefree characteristic-polynomial conjugacy. Its distinct
eigenvalues force every commuting matrix to be diagonal in this frame.
Mapping to the splitting field is continuous, so on the compact torus
set the diagonal entries and their inverses have bounded norms. The
images of the conjugators, composed with the fixed frame, also form a
compact set. The projected adjoint estimate applies to these two bounds.

Both the discriminant and the coordinate minor determinant commute with
scalar extension. Enlarge the constant to the norm of a base-field scalar,
square the inequality, and compare valuations on the base field. The
residue-normalized absolute value then gives the result by taking square
roots. The rank-zero case has empty determinants.

The calculation is derived from the regular group discriminant in Clozel,
*Invariant harmonic analysis on the Schwartz space of a reductive p-adic
group* (1991), printed p. 105 (PDF p. 116), and the compact splitting-frame
estimate in `GeneralLinearProjectedAdjointDiscriminantBound`.
