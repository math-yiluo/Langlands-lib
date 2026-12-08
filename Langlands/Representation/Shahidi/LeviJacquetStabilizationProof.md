# Stabilization of the Jacquet integrals along Levi-stable truncations

For a normalized cell section \(f_0\) with Whittaker value one, the difference
\(f-J(f)f_0\) pairs to zero with every equivariant functional by multiplicity one.
The identification of equivariant functionals with the algebraic dual of the
character-localized quotient then puts that difference in the span of the
twisted relations. Its expression in this span uses only finitely many
unipotent elements. A truncation functional with the required covariance for
those elements and value one on \(f_0\) consequently has value \(J(f)\) on \(f\).

The cutoff and open-cell section lemmas give \(f_0\) with compactly supported
integrand. The two-block Jacquet extension agrees with the full integral on
this section, so \(J(f_0)=1\) also proves that \(J\) is nonzero. The
multiplicity-one theorem for Shahidi induction applies to this extension
after twisting the two factors by opposite determinant powers.

Each unipotent element in the finite set factors into a Levi diagonal and a
radical translation. Choose a compact open Levi subgroup containing all
the diagonals and an additive threshold containing all the translation
coordinates and the support of the integrand of \(f_0\). The compact
containment lemmas in `LeviJacquetTruncation` give these thresholds.
On any compact open additive subgroup containing the threshold and
preserved by the Levi subgroup, both changes of variables preserve the
restricted Haar measure. The translation kernel and the inducing
Whittaker functionals supply the two factors of the standard character.
Continuity on the compact subgroup gives integrability and makes the
truncation integral a linear functional. This proves stabilization on
every section.

For the target, `shahidiTargetReversedSourceEquiv` identifies the sections
with source sections for the reversed pair at \(-s\) by arithmetic
reindexing. Reindexing sends the reversed block Weyl and radical matrices
to the matrices of the target integrand. Thus the integral on each
truncation uses the same matrix coordinates and measure as for the
reversed source. The rank map preserves the standard character, so the
pulled-back functional is equivariant. Surjectivity of the linear
equivalence preserves nonvanishing. These two source applications prove
`leviShahidiJacquetStabilization` with independent Haar measures for the two
integrals.

The two integrands come from F. Shahidi, *Fourier transforms of intertwining
operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984),
printed p. 72, equation (0.2) and the display following (0.3). The
compact-open truncation appears after (1.1) on printed p. 78. The
finite-relation argument above proves the Levi-stabilized formulation of
that truncation.
