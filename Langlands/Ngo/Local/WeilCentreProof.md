# Proof of the comparison at an integral branch

`Langlands.Ngo.Local.weilCentreComparison` proves
[`WeilCentreStatement`](WeilCentre.md). This gives the integral point
calculation for the comparison with the centre in Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Proposition 3.9.7, p. 53, following Corollary 3.9.6 on
p. 52. The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

Write \(X,Y\) for the character and cocharacter lattices, \(Q\) for the
root lattice and \(I\) for the group acting through \(w\). In the branch
calculation, \(R=K[[t]]\) with \(K\) algebraically closed, and \(L\) is a
finite extension of \(K((t))\) equipped with tame coordinates. The element
\(s\) generates \(w(I)\), and its order divides the extension degree.

## Tensor and branch evaluations

`weilCentre_natural` evaluates the map of tensor products on each
\(1\otimes\chi(\bar x)\). To compute the special branch character in
`weilBranchCharacter_centre`, lift a class in \(X_I\) to \(X\). Evaluation
of \(1\otimes a\) on this branch gives \(a\), proving the restriction
formula. Applying naturality to the residue map gives the same formula
for the reduction of every integral central section. Its specialized
character pulls back along \(X_I\to X/Q\).

For a general integral point, `weilGenericEval_integral` compares its
generic evaluation with the character obtained by applying the integral
branch \(b\). The tensor identity is additive, so it suffices to evaluate
\(z\otimes a\in C\otimes_R R\). Generic evaluation gives the scalar \(a\)
times the value of the generic branch on \(1\otimes z\). Agreement on
\(C\) identifies this with the image of \(b(a z)\) in \(L\).

## The class of an integral point

Invariance of the special branch under \(w(I)\) lets the reduction of the
point define a character \(\chi\) of \(X_I\). `tameBranchReduction` identifies
its pullback to \(X\) with the residues of the integral branch units. By `tame_integral_spec` and
`tame_constant_spec`, the generic evaluation and the constant point
`tameFixed` of \(\chi\) both have order zero on each character, with the
same residue as leading coefficient.
Thus the two tests in `tameRepresents` agree for every cocharacter. The
first tests the order on all of \(X\), the second the leading coefficient
on the kernel of the cyclic sum.

The lemma `integral_class` therefore uses `existsUnique_tameQuotient`
on the constant point, which satisfies the equivariance relation for the
generator. This avoids imposing any such relation on the generic
branch map. By `tameFixed_class` the class of the constant point is
\(j(\chi|_{(X_I)_{\mathrm{tors}}})\) included in \(Y_I\).
`existsUnique_centreTorsion` gives existence and uniqueness of the
identification \(j\) with the required pairing.

## The full image

Assume a homomorphism from generic fixed Weil points to \(Y_I\) satisfies
the tame formula. For an integral central section, choose a cocharacter
representing `centreToCoinvariants` of the specialized
component. The integral comparison and the branch restriction formula
then give the asserted value on the central section. Finally
`centreTorsion_ker` identifies the kernel of `coinvariantMap` with the
image of the centre components. Every such component occurs. Indeed,
`diagonalComponentProjection_surjective` lifts it to a character over the
algebraically closed residue field, and applying the constant power
series map to each value lifts that character to an integral section.
