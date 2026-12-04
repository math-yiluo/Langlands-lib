# Degree-one local effacement from the algebraization of finite coverings

## Statement

`AffineRiemannExistenceStatement` is the following proposition. Let \(X\) be a
smooth affine scheme over \(\mathbf C\) and \(\pi : T \to X(\mathbf C)\) a
surjective covering map with finite fibres, where \(X(\mathbf C)\) carries its
ordinary topology. Then there are an étale \(X\)-scheme \(U\) with finite
structure map and a homeomorphism \(e : U(\mathbf C) \cong T\) such that
\(\pi \circ e\) is the map \(U(\mathbf C) \to X(\mathbf C)\) given by
`classicalSiteMap`.

This is the essential surjectivity part of the Grauert–Remmert theorem in
SGA 4, Tome 3, Exposé XI, Théorème 4.3(iii), printed p. 73 (PDF p. 76),
restricted to smooth affine schemes and surjective coverings. There the
functor \(X' \mapsto X'(\mathbf C)\) is stated to be an equivalence between
finite étale coverings of \(X\) and finite coverings of \(X(\mathbf C)\). The
sketch of proof on printed pp. 73–74 (PDF pp. 76–77) uses Grauert–Remmert and
GAGA. This file states the proposition and does not prove it.

## Result

`artinConstantLocalEffacementDegreeOne_of_affineRiemannExistence` proves
`ArtinConstantLocalEffacementDegreeOneStatement` from
`AffineRiemannExistenceStatement`. That statement is the case \(q = 0\) of
`ConstantLocalEffacementAt`. Let \(X\) be smooth and affine over
\(\mathbf C\), \(R\) a commutative ring, \(M\) an \(R\)-module with finite
underlying set and \(x \in X(\mathbf C)\). Let \(C\) be the constant sheaf
\(M\) on \(X(\mathbf C)\). Every class in degree one of the right derived
functor of `sectionsOnEtaleObject X R (identityEtaleObject X.left)` at \(C\)
then dies on some étale neighbourhood \(U\) of \(x\). It dies under the map
induced by `sectionsOnEtaleObjectMap` for the structure arrow from \(U\) to
the identity étale object.

## Proof

Let \(I\) be an injective resolution of \(C\) and \(Z^1\) its cycles of
degree one. By `classOfCycle_surjective`, the class is represented by a
section \(c\) of the direct image of \(Z^1\) over the identity étale object.
The projection from the complex points of the identity étale object to
\(X(\mathbf C)\) is a homeomorphism. Restricting \(c\) along its inverse and
applying the inverse unit of `opensSheafEquiv` gives an ordinary global
section \(s\) of \(Z^1\).

By `degreeOneCycles_shortExact`, \(0 \to C \to I^0 \to Z^1 \to 0\) is short
exact. The space \(X(\mathbf C)\) is locally connected
(`locallyConnectedSpace_complexPoints_of_smooth`). Hence the germs of local
lifts of \(s\) to \(I^0\) form a surjective covering of \(X(\mathbf C)\) with
finite fibres (`sectionLifts_surjective`, `isCoveringMap_sectionLifts`,
`finite_fiber_sectionLifts`). `AffineRiemannExistenceStatement` realizes this
covering as \(U(\mathbf C)\) for a finite étale \(U\) over \(X\). Surjectivity
gives a complex point \(v\) of \(U\) over \(x\). By
`exists_pullbackSectionLift`, applied to the homeomorphism from
\(U(\mathbf C)\) to the covering, some global section \(b'\) of the ordinary
inverse image of \(I^0\) on \(U(\mathbf C)\) maps to the pullback of \(s\).

Let \(h\) be the structure arrow from \(U\) to the identity étale object.
`sectionsOnEtaleObjectIso` and `restrictionIsoOrdinary` identify sections
over \(U\) of the direct image of a sheaf with global sections of its
ordinary inverse image on \(U(\mathbf C)\). Transport \(b'\) along this
identification. The image of \(c\) under \(h\) corresponds to the pullback of
\(s\). By `pullbackOpenSection_top`, both are restrictions of \(c\) along
arrows into the complex points of the identity étale object. Two such arrows
agree because the projection of that object is a monomorphism. Hence \(b'\)
lifts the image of \(c\) under \(h\), and `rightDerived_app_eq_zero_of_lift`
shows that the class dies.

## Source

The source is SGA 4, Tome 3, Exposé XI
(`sga4-1973-tome3-deligne-xvii-original-scan`): Théorème 4.3(iii) and its
proof, printed pp. 73–74 (PDF pp. 76–77), and Lemme 4.5 in the case
\(q = 1\), printed p. 77 (PDF p. 80). The argument follows that degree-one
case. There \(H^1\) with coefficients
\(\mathbf Z/n\mathbf Z\) classifies principal coverings both on \(X\) and on
\(X(\mathbf C)\), and Théorème 4.3(iii) makes the comparison map bijective in
degree one. The proof here uses a variant of that argument. It algebraizes,
for an arbitrary finite module \(M\), the covering of local lifts of a
cocycle, which is a torsor under the constant sheaf, rather than a principal
covering classified by the class.
