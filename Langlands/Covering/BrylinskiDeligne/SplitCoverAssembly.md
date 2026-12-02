# Assembling a split cover from root and torus factors

Let \(f:H\to G\) be the map from the root factor, \(j:T\to G\) the
torus map, and \(1\to A\xrightarrow{i}E\xrightarrow{p}T\to1\) the torus
extension. `SplitCoverAssembly.Overlap` is the full inverse image
\(f^{-1}(j(T))\). In the split reductive application, \(H\) covers the
rational points of the simply connected cover of the derived group.
The overlap consists of the elements of \(H\) whose image in \(G\)
lies in the maximal torus.

`SplitCoverAssembly.Data` consists of a \(T\)-action on \(H\) lifting
conjugation in \(G\) and a homomorphism
\(\beta:f^{-1}(j(T))\to E\) satisfying \(j(p(\beta(x)))=f(x)\).
The action preserves the overlap since \(j(t)\) conjugates the subgroup
\(j(T)\) into itself. For \(x\) in the overlap, \(p(\beta(x))\) acts by
conjugation by \(x\) on \(H\). Acting on \(x\) by \(p(e)\) and applying
\(\beta\) gives \(e\beta(x)e^{-1}\) for \(e\in E\).

The \(E\)-action through \(p\) defines \(H\rtimes E\).
`Data.overlapHom` maps the overlap into this product by
\(x\mapsto(x^{-1},\beta(x))\). The action of \(p(\beta(x))\)
proves that this is a homomorphism. For \(g=(h,e)\), write
\(y=p(e)\cdot x\). The inner action identity gives equality of the
\(H\)-coordinates in \(g(x^{-1},\beta(x))=(y^{-1},\beta(y))g\).
Equivariance of \(\beta\) gives equality of the \(E\)-coordinates.
Thus the image is normal, and `Data.Cover` takes the quotient by it.
The two factor maps agree along \(\beta\).

Given homomorphisms \(u:H\to L\) and \(v:E\to L\), `Data.desc`
requires \(u(p(e)\cdot x)=v(e)u(x)v(e)^{-1}\) on \(H\) and
\(u(x)=v(\beta(x))\) on the overlap. The first equation gives a
homomorphism from the semidirect product, and the second kills the
antidiagonal. `Data.hom_ext` proves uniqueness since each quotient
element is a product of the images of the two factors.

The projection sends \([(h,e)]\) to \(f(h)j(p(e))\).
The torus factor \(E\) embeds since the only antidiagonal element with
first coordinate \(1\) is the identity. If the projection of
\([(h,e)]\) is in \(j(T)\), then \(h\) is in the overlap and the class
equals the image of \(\beta(h)e\). For injective \(j\),
`Data.torusPullbackEquiv` identifies \(E\) with the pullback by
sending \(e\) to \((\operatorname{torusFactor}(e),p(e))\).

Every class in the kernel of the projection has a unique torus
representative \(e\), since \(1\in j(T)\) and the torus factor embeds.
Injectivity of \(j\) turns \(j(p(e))=1\) into \(p(e)=1\), so exactness
in the torus extension gives \(e=i(a)\) for a unique \(a\in A\).
If the two factor images multiply onto \(G\), the projection is
surjective because \(p\) is surjective. Under these hypotheses
`Data.extension` gives the short exact sequence with kernel \(A\).
Every \(i(a)\) acts trivially on \(H\) because \(p(i(a))=1\).
If \(i(A)\) is central in \(E\), it commutes with both factors in the
semidirect product and its image in the quotient is central.

## Sources

Brylinski–Deligne, *Central extensions of reductive groups by \(K_2\)*,
Construction 1.7, printed pp. 16–17 (PDF pp. 12–13), uses the
antidiagonal quotient of a semidirect product for a common central
kernel. Section 6.7, printed p. 53 (PDF p. 49), applies the quotient
to the derived group and a torus complement. Gan–Gao, *The
Langlands–Weissman program for Brylinski–Deligne extensions*, §2.5,
printed pp. 198–199 (PDF pp. 216–217), gives the restriction diagram
with the full inverse image of the maximal torus in the simply
connected cover of the derived group. The construction here combines
the quotient method with this full overlap for groups of points and
takes the action and comparison as explicit inputs.
