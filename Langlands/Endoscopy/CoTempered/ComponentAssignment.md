# Detecting the assigned extension on a terminal summand

The outer trace prescription in AGIKMS, arXiv:2410.13504v3, §4.4,
distinguishes extensions that have the same restriction. This module gives
an internal criterion for using that prescription in the single-piece
situation of Proposition B.3.2(2a). Write \(K\) for the identity component,
\(\epsilon\) for the chosen outside involution, and \(\delta\) for the
nontrivial character of the quotient.

## Recovering the extension

Suppose two irreducible admissible representations have a nonzero
intertwiner on \(K\). `ComponentAssignment.equiv_iff_outer` identifies
equivalence on the full group with equality of distribution characters on
tests vanishing on \(K\). Clifford theory gives equivalence directly or
after twisting the second representation by \(\delta\). In the latter
case the first distribution on \(f\) is the second on \(\delta f\).
On \(g=f-\delta f\), which vanishes on \(K\), the two distributions
agree by hypothesis and are negatives by the twist formula. Thus the
second vanishes on \(g\), proving equality on every \(f\). Character
separation gives the full equivalence. This argument also covers
representations whose outer character vanishes identically.

For an old label \(\pi\), let \(r\) be `M.rank π`, and assume
`M.Computes π` for the assigned model `M.sharp π`. For any character
\(\chi\) trivial on \(K\), `assigned_iff` proves that a terminal image
\(\sigma\) as above is equivalent to \(\chi\otimes M.\mathrm{sharp}(\pi)\)
exactly when all outer tests satisfy

\[
 (-1)^r\Theta_\sigma(f)=\chi(\epsilon)M.\mathrm{outer}(\pi)(f).
\]

Here the nonzero map is into the restriction of the assigned model.
Twisting that target leaves the restriction unchanged. If the raw trace
has sign \((-1)^d\), `OuterFormula.of_degree` uses
\((-1)^r=\chi(\epsilon)(-1)^d\). In degree zero and rank one,
`OuterFormula.rank_one` gives the determinant correction illustrated
by the split orthogonal plane in Example 4.4.1. It allows a determinant self-twist.

## Comparing the whole induction

`outside_of_regular_test` uses the deformation of `ComponentSpecialization`
for the precise comparison of `AubertModel`. Once regular specialization
gives a common sign, testing the outside equation on one vector with
nonzero image determines the sign for every vector. This applies even
if the special fibre is reducible.

`DualImages.ofComponentAssignment` takes this test for \(\chi\) and
the hypotheses of `assigned_iff` for each terminal summand, all with
the same \(\chi\). The resulting full equivalences on the total and
the parts allow `DualImages.ofCommonCharacter` to remove the twist
from the entire functor. The summand maps then have the assigned full
models as targets. `fullEndomorphisms_of_regular` already applies
independently of the sign. The regular deformation, geometric test of
the total comparison, and trace computations are hypotheses here.
