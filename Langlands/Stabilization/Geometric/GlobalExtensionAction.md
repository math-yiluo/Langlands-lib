# Conjugation on global elliptic extensions

Arthur, *On the transfer of distributions. Weighted orbital integrals*,
proof of Lemma 9.2, pp. 91–94, regroups the extensions in (9.14) under
the outer group of the fixed Levi datum. See also *A stable trace
formula I*, Lemma 10.2, pp. 133–134. We construct the action on the
individual marks of `GlobalExtensionOrbits` for `ArithmeticRow.Inclusion`.
The two matrix groups use the same Weil group.

## Incidence

The splitting of the endoscopic Levi group gives an element of its
embedded image above each Weil element. Consequently containment of
this image in an ambient endoscopic group is equivalent to the product
condition in `IsExtension`. Given $y$ in the ambient endoscopic group,
choose $z$ in the image with the same projection. Then $yz^{-1}$ belongs
to the ambient endoscopic dual group, proving the required factorization.
The converse uses the identity in this dual group. `extension_iff` keeps
ellipticity and containment of the semisimple cosets unchanged.

## The quotient action

For $x$ stabilizing the Levi mark, `conjugate_extension` applies
`GlobalStandardEndoscopicDatum.conjugate`. Ellipticity is preserved.
The parameter coset transforms by conjugation because $x$ centralizes
the ambient centre. Containment of both the coset and the embedded
subgroup is preserved because $x$ fixes the Levi mark. Thus `translate`
is defined on the subtype of marks realized by elliptic extensions.
The multiplication law for `ExtensionMark.move` gives `permutation`.

`inner` is the subgroup of the stabilizer whose image under
$x\mapsto (x,1)$ belongs to the embedded endoscopic Levi group.
Stabilization of the subgroup proves normality. Each inner element
belongs to the dual of every incident extension. It normalizes the
extension group and commutes with its semisimple element and the
ambient centre. Hence it acts trivially on each mark, and `action`
descends to the quotient `Outer`. This does not assert faithfulness
of the quotient action or finiteness of either the group or the set.

`enumeration` uses the marks themselves as indices, choosing an
incident datum witnessing each mark. The chosen data have distinct
marks and every incident datum has one of those marks. Consequently
`lookup_enumeration` is the identity before taking any orbits.
