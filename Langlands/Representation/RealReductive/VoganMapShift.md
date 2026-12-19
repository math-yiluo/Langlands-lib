# Dimension shifting for pair module maps

`ModuleRep.ShortPresentation Y U T` records a short exact sequence
\(0\to Y\xrightarrow{j} U\xrightarrow{p} T\to0\) of test modules. Its `descend` lemma factors maps vanishing on the image of \(j\) through \(p\). A linear section gives the factorization, and surjectivity gives equivariance of the resulting map for both actions.

The construction is an internal dimension shift for computing compact multiplicities. Let \(I\) resolve \(C\) by injectives and let \(U\) be projective for maps to modules in the universe of the resolution. For \(n=0\) assume additionally that all maps from \(U\) to \(C\) vanish. Then `IsInjectiveResolution.map_shift` transfers linear representatives of degree \(n+1\) cohomology of maps from \(T\) into \(I\) to representatives in degree \(n\) for \(Y\), with the same parameter space.

The proof compares a map \(g:U\to I^n\) and a map \(a:T\to I^{n+1}\) satisfying \(dg=ap\). Then \(gj\) is a boundary exactly when \(a\) is. Indeed, if \(gj\) is a boundary, extend its primitive across \(j\) by injectivity and subtract the differential of the extension from \(g\). The remaining map descends to a primitive of \(a\). In degree zero, \(gj=0\) suffices for descent directly. Conversely if \(a=db\), the difference \(g-bp\) is a cocycle. Projectivity and exactness make it a boundary in positive degree, and the extra hypothesis makes it zero in degree zero. Restriction to \(Y\) gives the result.

For each representative \(a\), lift \(ap\) through the differential using projectivity and exactness. Linear lifting in the arrow spaces makes \(g\) depend linearly on the parameter. Take \(gj\) as the new representative. Every cocycle from \(Y\) extends to a map on \(U\) by injectivity. The differential of this extension descends to a cocycle from \(T\). Applying the boundary comparison to differences shows that the unique parameter representing the latter cocycle also uniquely represents the original one.
