# Uniform rank for a selected Hecke trace

The multiplicity formulas of Arthur, *The Endoscopic Classification of
Representations*, §1.5, Theorem 1.5.2, pp. 45–46, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
arXiv:1206.0882v5, §2.5, Theorem 2.5.2, pp. 34–35, motivate comparing
traces on a selected part of the discrete spectrum. The rank estimate
here is a derived analytic step. It uses the finite spectral window of
`FiniteWindow` and adapts the eigenvector argument of `HeckeRadius`,
`HeckeDetection` and `HeckeCasimir` to every irreducible copy of a
selected class.

Fix a radius, a selection, and a Hecke bound $b$. The subspace
`Selected.profile` consists of vectors fixed by the finite level of $b$
whose compact orbit coefficients belong to the coefficient space of $b$.
Assume a `SpectralFrame`. Its common norms identify the archimedean
data across the levels contributing to the selection. The infinitesimal
character acts on each irreducible copy, so the signed sum of squares
acts by a scalar bounded at the fixed radius.

`detects_profile` takes a nonzero profile vector in such a copy. Inside
the copy the finite-level fixed vectors form a closed subspace stable
under the archimedean action, because the finite and infinite factors
commute. An adapted frame gives a smooth unit eigenvector there pairing
nontrivially with the given vector. Unitarity puts the corresponding
matrix coefficient in the prescribed coefficient space. The elliptic
operator agrees with the one defining the spectral blocks. Its eigenrow
has real eigenvalue at least one. The compact squares identity and signed
scalar estimate now bound that eigenvalue independently of the copy.
Thus the eigenvector belongs to a single finite-dimensional window.
Orthogonal projection to any irreducible copy preserves the profile,
so `Detects.finite` gives `finite_profile` for the whole selected sum.

By `operator_mem_profile`, the compressed Hecke operator takes its values
in that profile whenever the test satisfies the bound. This follows from
the left invariance and compact coefficient properties of translates.
`RankBound.ofFrame` pulls the profile back to the selected space and
embeds the pullback into the finite-dimensional intersection just proved.
Its dimension gives one common rank bound for the linear family of tests.
The estimate on the Haar integral of the absolute value of a test in terms
of the parameter norm is a separate hypothesis.
