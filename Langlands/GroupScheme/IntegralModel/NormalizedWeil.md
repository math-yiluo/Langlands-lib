# The normalized fixed Weil model

Let \(R\) be a domain with fraction field \(F\), and \(C\) a finite
\(R\)-algebra. Put \(B=\overline R^{\,F\otimes_R C}\), the integral
closure in the generic algebra. Write \(P_D\) for the fixed Weil functor
\[
 P_D(A)=\operatorname{Hom}_W(X,(D\otimes_R A)^\times)
\]
for a group \(W\) acting on the algebra \(D\) and on the additive group
\(X\). An action on \(C\) induces one on \(B\).

## The comparison and the model

Suppose the natural map \(F\otimes_R B\to F\otimes_R C\) is bijective.
The module proves that \(F\otimes_R(C\to B)\) is bijective, since the
former map is its left inverse. Transporting along this identification
preserves étaleness of the generic algebra. Switching tensor factors also
identifies \(B\) with the integral closure of \(R\) in \(B\otimes_R F\).

Suppose \(G,H\) are affine group schemes over \(R\), with \(H\) smooth,
and the following maps are given on the category of affine tests.

* A natural transformation \(j:G(-)\to P_C\) becomes invertible on
  \(F\)-algebras.
* A natural isomorphism \(d:H(-)\simeq P_B\) identifies \(H\) with the
  normalized fixed Weil group.

`normalizedComparison` is the composite of \(j\), the map \(P_C\to P_B\)
induced by normalization, and \(d^{-1}\). `isIso_normalizedComparison`
proves invertibility on all \(F\)-algebras using `FixedWeil.coverIso`.
The resulting `normalizedModel` of \(G_F\) has group \(H\).
`normalizedModel_compatible` proves that the base change of the actual
comparison morphism followed by the model's generic identification is the
identity on \(G_F\).

## The geometric disc

`NormalizedNeronStatement` specializes to \(R=k[[t]], F=k((t))\), with
\(k\) algebraically closed, \(C\) finite free with étale generic fibre,
\(X\) a finite free lattice, and \(W\) finite of order invertible in \(k\).
For every affine commutative \(G\) and \(j\) as above, it asserts the
generic bijectivity for \(B\), existence of a smooth affine commutative
\(H\) and \(d\) as above, and the following properties of the resulting
model \(M\).

* It satisfies `IsFiniteTypeNeron`, the extension property for smooth
  quasi-compact group schemes with a specified generic isomorphism.
* Its integral point map is injective with image the greatest bounded
  subgroup of \(G_F(F)\).
* There is a surjection onto some \(\mathbb Z^n\) with this image as kernel.

This is a derived version of the construction in Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Publ. Math. IHÉS **111** (2010), pp. 48–49,
§3.8.1 and Proposition 3.8.2. For a cameral cover the original comparison
comes from §2.4. Here its generic invertibility is a hypothesis. The
existence and Néron assertions are stated separately from their proof.
