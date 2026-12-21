# One family of representatives for both Levi classes with the forward Weyl action

The torus comparison in `DiagramForwardRestrictedShift` acts on
cocharacters by the inverse transpose of the character action. This
convention sends each coroot to the coroot indexed by the forward
Weyl permutation.

`DiagramForwardRepresentativesStatement` combines the choices of representatives
in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §5.4,
pp. 153–154, (3)–(6). It concerns the indexing of the sums. It makes no
assertion about transfer factors or values of orbital integrals.

Work over a nonarchimedean local field \(F\) of characteristic zero
with algebraic closure \(K\). Take a [restricted shift](DiagramForwardShiftRestriction.md)
with smaller and larger groups \(R,M\) downstairs (`s,n`) and their
preimages \(R_{\rm sc},M_{\rm sc}\) in the ambient simply connected
cover (`r,p`). Assume \(R_{\rm sc}\) is quasi-split, the full toral
coordinate of \((u,v,w)\) is regular, the central term \(\bar Z\)
has coordinate \(w\), and the barred stable Lie class \(U\) of \((u,v)\)
has a rational point. Let \(V,W\) be the rational loci of the shifted
stable Lie classes in \(R,M\). Write \(i,j\) for the Lie inclusions
downstairs and upstairs, respectively.

The conclusion includes [`IdentifiesClasses`](DiagramForwardRestrictedClasses.md)
for (4). In addition `CommonRepresentatives` asserts that \(V\) is
nonempty and supplies a central shift \(Z\) in \(R\), with shift \(iZ\)
in \(M\), and an \(R(F)\)-equivariant projection on Lie points. The
action upstairs restricts to the adjoint action along
\(\pi:R_{\rm sc}(F)\to R(F)\). For \(X\in V\), the projection
\(X_{\rm sc}=\mathrm{pr}(X)\) and its image \(jX_{\rm sc}\) belong to
the two corresponding classes upstairs and have shifted images \(X,iX\).

Starting at any \(x\in V\), `lieClassPoint` gives a finite family
\(X_k\) representing the \(R(F)\)-orbits in \(V\). The same indices give
representatives \(iX_k\) for the \(M(F)\)-orbits in \(W\). For fixed \(k\)
the [transporters](SimplyConnectedOrbits.md) \(a_{k,c}\) indexed by
the \(\pi(R_{\rm sc}(F))\)-orbits in \(R(F)X_k\) are distinct.
Over the finite set of pairs \((k,c)\), the points
\[
 a_{k,c}^{-1}\cdot\mathrm{pr}(X_k)
\]
represent the \(R_{\rm sc}(F)\)-orbits of the smaller class upstairs.
This uses the inverse on the left as in the orbital integral of (5).
