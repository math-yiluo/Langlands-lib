# Normalizing the root maps and reaching the negative orbit

Fix a split pinning \(p\) over a field \(k\). The two results in this module
separate the construction of `KostantRootMaps` from the orbit calculation for
an arbitrary such family.

## Normalization

Suppose \(|W|\) is a unit in \(k\). For each simple root \(\alpha\), let
\(C_\alpha\) be the tangent of the coroot composed with the torus inclusion
(`corootH`). In finite coordinates for the adjoint representation,
differentiation on a weight vector \(w\) gives
\[
 [H,w]=d\chi(H)w,\qquad w\in\mathfrak g_\chi,
\]
where \(H\) comes from the torus and the scalar is the dual-number coefficient
of the character on its tangent. Thus
\([C_\alpha,e_\alpha]=2e_\alpha\) for the nonzero pinned vector
\(e_\alpha\). The reflection in \(\alpha\) has order two, so \(2\) divides
\(|W|\) and is nonzero in \(k\). This proves \(C_\alpha\ne 0\). The
argument only uses a reflection when given a root.

Choose a linked rank-one pair for each simple root. The pinning trivialization
writes its positive tangent as \(X_\alpha=d_\alpha e_\alpha\).
The negative tangent \(Y_\alpha\) satisfies
\([X_\alpha,Y_\alpha]=C_\alpha\) by `LinkedRoots.bracket_eq`, forcing
\(d_\alpha\ne 0\). Given integral scales \(c_\alpha\) with unit images in
\(k\), put \(s_\alpha=c_\alpha d_\alpha\). Precompose the positive map
with multiplication by \(s_\alpha^{-1}\) and the negative map with
multiplication by \(s_\alpha\). Both maps remain equivariant. The product
of the two arguments is unchanged on each test scheme, so the rank-one
relation persists. The resulting positive tangent \(E_\alpha\) satisfies
\(c_\alpha E_\alpha=e_\alpha\). This gives `PinnedOrbit.rootMaps`.

## Correction in successive negative degrees

Let \(H\) come from `RegularCartan p`. Write
\[
 D_n=\sum_{i>n}\mathfrak g_{-i}\qquad(n\ge 0)
\]
for `deeper`, using the principal grading. The proof of `reach` shows that
every \(H+f\), \(f\in D_0\), is \(\operatorname{Ad}(v)H\) for some
\(v\in U^-(k)\).

Take a root \(\alpha\) of height \(-n\), \(n>0\), and an error term
\(e\in\mathfrak g_\alpha\). Since \(d\alpha(H)\ne 0\),
`KostantRootAction.rootTranslation` gives a root point sending \(H\) to
\(H-e\). Its root pairs positively with the opposite cocharacter, placing
the point in \(U^-\). On a vector of weight \(\beta\) in degree \(-i<0\),
the difference from the identity lies in weights \(\beta+j\alpha\),
\(j\ge 1\). Pairing with the positive cocharacter gives degrees
\(-i-jn<-n\). Decomposing the principal grades into torus weights proves
this estimate on all of \(D_0\) (`shifts`).

Consequently \(H+y\) with \(y\in D_0\) goes to \(H+y'\) with
\(y'\in D_0\) and \(y'-y+e\in D_n\). This holds for every starting
\(y\), so composing corrections adds the errors they remove modulo \(D_n\).
Induction on the sum of root spaces gives `step` for the entire degree
\(-n\).

Start at \(H\) with error \(-f\in D_0\). At each stage split the current
error in \(D_n\) into a term of degree \(-(n+1)\) and a remainder in
\(D_{n+1}\), then correct the former. At `coxeterBound p.base` the remaining
submodule is zero by the bound on principal grades. This bound only counts
degrees. Finally, each summand of `r.lowering` has weight the negative of a
simple root and hence degree \(-1\). Applying `reach` gives
`PinnedOrbit.negative` for every linked family \(r\).
