# A global Levi datum and the local supplementary row

Arthur, *A stable trace formula III. Proof of the main theorems*, p. 26
and Proposition 3.1(b′), p. 30, uses a global endoscopic Levi datum in
the index of the map and its localization in the weighted distribution.
The localization may fail to be elliptic. `LocalizedLevi d v e` records
the relation between a representative `d` of the global datum, a finite
place `v`, and the local weighted datum `e`. The comparison is for the
ordinary case of the defining equations of *A stable trace formula I.
General expansions*, §6, pp. 81–85.

The global object is a `Setting.Datum` for the Levi. The arguments do
not need global ellipticity or relevance, so they apply in particular
to representatives satisfying `Setting.IsEllipticRelevant`. The lemma
`principal_iff` identifies the principal class with centrality of the
parameter. For the converse to `IsPrincipal.s_mem_center`, the centralizer
of a central parameter contains the full dual group. Its identity
component is the full group by connectedness. `isPrincipal_iff_dual`
then recovers the equality of L-groups.

`restriction` first uses the global localization map, including the
local coboundary condition, and then pulls back by a continuous
isomorphism of local Weil groups. For the completion of the number
field with its canonical local field structure, `exists_identify`
obtains such an isomorphism over the absolute Galois group from the
arithmetic `Setting.WeilModel`. The general lemmas use only the
isomorphism, so the local field and its coordinates can be specified
separately. The use of those coordinates for the given group and place,
and the matched transfer on the auxiliary target, are inputs.

`canonical` uses the restricted datum directly. `LocalizedLevi` also
allows any equivalent representative in these matrix coordinates.
Absolute noncentrality survives restriction and conjugation followed
by a central shift. `elliptic_iff` uses the dense Weil pullback theorem
for the change of local coordinates and the ellipticity comparison for
equivalent representatives. Consequently a row in `ComparisonInputs`
forces ellipticity of the **localization**. No such implication from
global ellipticity is used.

`supplementary_eq` applies `ArthurIndividualData.supplementary_eq` with
the untwisted and noncentral parameter just obtained. It gives equality
of distributions on every stable geometric argument for the same
invariant input and compatibly transported lower rows. `common_equations`
realizes the equations in shared coordinates with the prescribed smaller
target bounds. The nonelliptic case lies outside this comparison.
