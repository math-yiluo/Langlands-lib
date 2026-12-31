# Comparing the rigidified group on the pointed open

`projectRegularMark` composes the section of the changed family with the comparison map. Its first projection is the original restricted parameter point and its second projection gives the required mark. After any field test the two projections identify the resulting map to the original family with the section defined by `restrictedMark`. The parameter equation then carries membership in the inverse image of the regular open to regularity for the original parameter.

`pointedRigidifiedRanks` compares the universal evaluations by `evaluation_changeRepresentation` and `changedParameter_compares`, then restricts the comparison by `pointedCentralizerComparison`. The pointed mark lies in the regular open by `MarkedSplitCameralProof.pointed_value`. Apply the preceding projection argument. First `rigidifiedParameterChange` restricts the given group to the pointed anisotropic open. Next `rigidifiedCurveChange` gives a rigidified model on the original curve with exactly this group. The proof of this identification precedes the relative dimension hypothesis. For the ranks, assume the restricted group is smooth of relative dimension \(d\) and apply `rigidifiedFamilyRanks` with the projected mark and the given extension invariance of the original `cameralDelta`.

It remains to check three hypotheses on each geometric fibre. The anisotropic restriction implies vanishing integral cocharacter invariants for the second subgroup of the label. `coinvariantFiniteness` and `fixedTorusTangent` give finiteness of the fixed subgroup scheme, and the assumed fixed-vector test over the geometric field gives formal unramifiedness. Using `picardDiscProduct`, `UnframedPicardPremise` and `NeutralNormPropernessPremise`, `pointedCameralRank` now gives the unframed rank and the dimension of the group at the projected mark. For the section bound, `pointedComponentBaseChange` recovers a split component over the original curve with precisely the same label. Apply `sectionBound_of_component` there with the same finite and formally unramified fixed subgroup. These three facts give the framing projections, the two ranks, the formula at arbitrary scheme points and the equality of strata after every pullback.

Write \(g:Q\to U\) for the map to the original regular base and
\(e\) for the rank of the character lattice. At a geometric point
\(z\) of \(Q\), the unframed affine rank is \(m=\Delta(gz)\) and the
marked group has dimension \(e\). The framed ranks are therefore
\((a,e+m)\), with \(a+m+e=d\). On every pullback to \(T\to Q\),
the locus of affine dimension \(e+n\) is the inverse image of the
level \(n\) of the descended defect on \(U\), as a set of points.
