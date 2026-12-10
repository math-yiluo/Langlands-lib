# The Weyl lift of a root reflection on an elliptic Cartan

`compactCartanRootReflectionNormalizer` packages the compact root
reflection exponential as a member of the Cartan normalizer. The
calculation applies to any normalizer element whose adjoint action on
the elliptic Cartan Lie algebra is the root reflection \(s_\alpha\).
Its inverse adjoint action is also \(s_\alpha\), since a root
reflection is involutive.

Let \(P\) be a positive system and \(Q=s_\alpha P\). The involution
\(\beta\mapsto -s_\alpha\beta\) preserves \(Q\setminus P\).
By the reflection formula, a fixed root of this involution is a real
multiple of \(\alpha\), using that all roots are imaginary on the
elliptic Cartan. Reducedness on real lines gives only
\(\alpha\) and \(-\alpha\), of which exactly one lies in
\(Q\setminus P\). The product of sign factors on every two-element
orbit is one. The fixed root contributes \(-1\), giving
`imaginarySignature_of_adjoint_eq_rootReflection`.

If the underlying Cartan point \(c\) is fixed by conjugation by the
normalizer element, the root characters for paired roots are
reciprocals at \(c\). This follows from transport under conjugation
and inversion under root negation. At a point with
\(\xi_\alpha(c)=1\), the fixed root also contributes one. The shift
character for \(P\) and \(Q\) is therefore one at \(c\). The base point
and the square-root coordinate are both fixed, giving
`rhoCoverWeylHom_eq_of_adjoint_eq_rootReflection`.
