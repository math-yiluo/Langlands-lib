# Translated squares on ordinary norm-one Hecke tests

## Closure statement

For a number field \(F\) and an affine group scheme \(G/F\), locally of
finite type and smooth of relative dimension \(d\), put \(H=G(\mathbb A_F)^1\).
Let \(D\) be `TestCompacts` and let \(m\) be any Haar measure on \(H\).
`NormOneSquareStatement` asserts that, whenever \(f\) is the restriction
of an ordinary adelic Hecke test for \(D\), the same is true of

\[
 x\longmapsto \int_H \overline{f(y)}f(g^{-1}yx)\,dm(y)
 \qquad (g\in H).
\]

The integral uses the norm-one subgroup, including when it has measure zero
in the adelic group. The conclusion concerns membership in `D.normOne`.
It permits a different type bound or finite level for the new test.

This auxiliary proposition is derived from the translated-square criterion
for the independence step of Arthur, *A stable trace formula* III, §9,
pp. 131–132. The reason to expect the closure property is that an ambient
lift of \(f\) can be used in the second factor for arbitrary adelic \(x\).
Right translations of this extension act on the second factor. For left
translations by elements of the compact groups one can change variables in
\(y\) and put the translations on the first factor. The compact groups lie
in the norm-one subgroup and have trivial modular character. This file
states closure without proving it.

## Conditional consequence for central characters

`normOne_independentOn_of_lifts` assumes `NormOneDetectionStatement`
and `NormOneSquareStatement`. Fix a set of irreducible unitary classes
of \(H\) with a common character \(\chi\) on a central subgroup \(Z\).
Assume compatible measures for \(H\), \(Z\) and the left quotient, with
right invariant measure on \(Z\). Consider a family of compactly supported
continuous lifts indexed by a set \(V\), such that their `CentralLift.project`
images cover the projections of `D.normOne` for this character.
Suppose the integrated operators of the selected classes are trace class
on these lifts.

The theorem proves that if a character sum with coefficients indexed by
the selected classes is summable and zero on every such lift, then every
coefficient is zero. Equality of projections first transports traceability
to `D.normOne` by `UnitaryClass.character_eq_of_project_eq`. Detection
and closure now give `HasTranslatedSquares` by
`hasTranslatedSquares_of_closed`. Its theorem `independentOn_of_lifts`
uses equality of projected character values to conclude independence
on \(V\). The conclusion concerns ordinary characters with a fixed central
character, as in the discrete expansion in *A stable trace formula* I,
§3, (3.6). It makes no assertion about stable characters on unstable tests.
