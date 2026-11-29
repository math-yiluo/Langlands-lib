# A positive Levi central ray for the proper-parabolic modulus

For a proper parabolic subgroup \(P=MN\) of a connected reductive group over a number field, this module constructs a smooth one-parameter subgroup of the infinite points of the Levi \(M\) that lies in the positive split centre and along which the logarithm of the modulus character of \(P\) grows at a strictly positive rate. The conventions are those of Delorme: the map \(H_P\), the positive split component \(A_P^\infty\) on which \(H_P\) is an isomorphism onto \(\mathfrak a_P\), the element \(2\rho_P\) defined by the absolute value of the adjoint determinant on the Lie algebra of the radical, and the set \(\Delta_P\) of restricted simple roots. [On the spectral theorem of Langlands, §2, pp. 5–6](https://doi.org/10.1016/j.aim.2023.109107) The ray is a derived construction and is not stated in the source. Its intended use is the proof of (4.6), where a central spectral parameter has to vary along a direction on which it is not constant. [On the spectral theorem of Langlands, §4.2, (4.6) and its proof, pp. 17–18](https://doi.org/10.1016/j.aim.2023.109107)

## The statement and its scope

`ProperParabolicPositiveModulusRayStatement` is a property of two supplied maps of affine group schemes of finite type over a number field \(F\): `p` from \(P\) to \(G\) and `l` from \(M\) to \(P\). It says that if \(G\) is connected reductive and the range of `p` is not all of \(G\), then for every supplied witness `SmoothOfRelativeDimension d` for \(M\), which fixes the smooth structure on the infinite points of \(M\), there are a map \(c\) from \(\mathbb R\) to the infinite points of \(M\) and an element \(C\) of the real character dual of \(P\) such that

- \(c\) is smooth, \(c(0)=1\) and \(c(s+t)=c(s)c(t)\);
- every \(c(t)\) commutes with every infinite point of \(M\);
- the adelic point with infinite part \(c(t)\) and trivial finite part lies in the canonical positive split-centre subgroup of \(M(\mathbb A)\);
- the character logarithm in \(P\) of the image of that point under `l` is \(t\cdot C\);
- \(C\) is strictly positive on the adjoint determinant character \(\chi=\det(\mathrm{Ad}\mid \operatorname{Lie}P)\) of \(P\).

The proposition does not itself say that `l` is a Levi subgroup of `p`, and it is not true for arbitrary maps: if \(M\) is the trivial group then \(c\) is constant, so \(C=0\). The theorem `properParabolicPositiveModulusRay` proves the proposition for maps `p` and `l` that carry a supplied `ParabolicRootPresentation p l a` with a split component `a` from \(A\) to \(M\). The compatibility of this presentation identifies `p` as a standard parabolic, `l` as its Levi and `a` as its split component, and the theorem depends on it.

## The construction

`exists_smooth_splitComponentRay` treats a split component `a` from \(A\) to \(M\) and a functional \(\ell\) in the real character dual of \(A\). The normalized positive logarithm identifies the positive torus of \(A\) with that dual, and the ray is the inverse logarithm of the line \(t\cdot\ell\), mapped into \(M\). In splitting coordinates the inverse is the smooth map `logarithmicPoint` applied to a real linear map, in which each coordinate is divided by the degree of \(F\). The positive points have trivial finite part, and centrality comes from centrality of the split component.

`parabolicModulus_restrict_splitComponent` computes the restriction of \(\chi\) to the split component. The defining split-component cocharacter \(\nu\) of the presentation realizes the parabolic and the Levi as its dynamic parabolic and centralizer. The Levi restriction of \(\chi\) is the determinant on the radical plus the adjoint determinant of the Levi, and the latter restricts trivially to the central split component. The restriction is therefore the sum of the weights that pair positively with \(\nu\), counted with the dimensions of their weight spaces. This is the algebraic counterpart of \(2\rho_P\).

`parabolicModulus_positive_on_definingCocharacter` proves that \(\nu\) pairs strictly positively with this restriction when \(G\) is connected reductive and the parabolic is proper. A proper standard parabolic omits a simple root; its restriction to the split component is a weight of nonzero multiplicity that pairs positively with \(\nu\), and all other terms of the finite sum are nonnegative.

`properParabolicPositiveModulusRay` takes \(\ell\) to be the functional of \(\nu\) and \(C\) its image in the real character dual of \(P\). The logarithm in \(P\) follows by functoriality along the split-component and Levi maps, and \(C(\chi)\) is the pairing of the preceding paragraph.
