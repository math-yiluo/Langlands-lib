# Rigidified ranks on the pointed anisotropic open

`PointedRigidifiedRanksStatement` applies the framing comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.5.6 and Proposition 4.5.7, to the affine ranks of §4.9.3 and levels of §5.6.6. This is a derived family statement. It compares a scheme of framed classes on the changed curve with the defect on the original regular base.

## The two families

Use the data of `PointedCameralRankStatement` on a smooth proper geometrically connected curve \(X/k\) in good characteristic for the reduced root datum. The full commutative group with dilation has a regular root evaluation, and its twist \(J_0\) by \(D\) is smooth and affine. The finite twisting group has a finite étale surjective torsor presentation. The universal parameter comes from a representation of the base. On the pullback curve \(Y\) use the changed representation, the pulled back group and a comparison of the two regular bases commuting with the inclusions.

Let \(Q\) be the inverse image of the original anisotropic open on the pointed space of \(Y\). The given monodromy labels must cut out \(Q\) by vanishing of the integral cocharacter invariants. Assume `DeltaExtensionInvariant` for the original `cameralDelta` \(\Delta\), and let \(g\) map \(Q\) to the original regular base by forgetting the marking and comparing regular bases. The mark on \(Y\) projects to a mark on \(X\) over \(Q\) that remains regular on every field fibre.

## Hypotheses and ranks

`UnframedPicardPremise` and `NeutralNormPropernessPremise` are explicit geometric hypotheses for the model of unframed classes and properness of the neutral norm group. For a basis of the cocharacter lattice, assume on each geometric point of \(Q\) that the second subgroup of its label fixes only the zero vector over the geometric field. This is the tangent condition for the fixed subgroup scheme. Integral vanishing alone is not used to infer it.

Given a rigidified representation on the pointed space of \(Y\), let \(G\) be its group restricted to \(Q\). The same group represents the original restricted parameter with the projected mark. Suppose \(G\) is smooth of relative dimension \(d\). Each geometric fibre represents the framed classes there and admits `HasFramingProjection` to every unframed model. With \(e\) the rank of the character lattice and \(m=\Delta(gz)\), the Chevalley ranks of the fibre at \(z\) are exactly \((a,e+m)\) for an \(a\) satisfying \(a+m+e=d\). Thus the marking contributes \(e\) to the affine dimension.

At every scheme point the affine dimension equals \(e\) plus the descended defect. On any pullback along \(T\to Q\), the stratum of affine dimension \(e+n\) equals the inverse image of defect level \(n\) as a set. The assertion assumes the starting presentation and its relative dimension for these numerical conclusions.
