# Correspondence classes of tensor-unit coefficient maps

The module computes the class of a coefficient map that comes from a section and an
identification of the source with the tensor unit. It uses
`CategoryTheory.Verdier.correspondenceClassEquiv` and
`CategoryTheory.Verdier.uncurry_correspondenceClassEquiv_symm` from weil-conjectures.

Let \(P \dashv S\) be an adjunction between braided monoidal categories, with \(P\) taking
objects from \(C\) to \(D\) and \(D\) monoidal closed. Let \(F : D \to C\) have a unit
isomorphism \(\varepsilon_F : \mathbf{1}_C \simeq F(\mathbf{1}_D)\). The projection morphism
\(P(A)\otimes M \to P(A\otimes F(M))\) is assumed unital at \(A=\mathbf{1}_C\) and
\(M=\mathbf{1}_D\), in the form expressed by the right unitor and \(\varepsilon_F\).
Given \(\varepsilon_M : \mathbf{1}_D \simeq M\), `unitIhomIso` identifies \(N\) with
\([\mathbf{1}_D,N]\) by the unit isomorphism for the internal hom, then with \([M,N]\)
by precomposition with \(\varepsilon_M^{-1}\).

For a section \(\iota : \mathbf{1}_C \to S(N)\), `correspondenceClassEquiv_symm_of_unit`
computes the inverse class bijection on
\(F(M) \to F(\mathbf{1}_D) \to \mathbf{1}_C \xrightarrow{\iota} S(N)\).
The result is the transpose \(P(\mathbf{1}_C)\to N\) of \(\iota\) followed by
`unitIhomIso`. At \(M=\mathbf{1}_D\), the proof converts the projection morphism from the
right unitor to the left unitor by braiding. It then uncurries the class, uses naturality
of the adjunction and cancels the unit isomorphism with its inverse. Naturality of the
class bijection in \(M\) gives the formula at an object isomorphic to \(\mathbf{1}_D\).

`homEquiv_class_comp_of_unit` allows the coefficient map to be given through isomorphisms
\(A \simeq F(M)\) and \(B \simeq S(N)\), with a section \(\mathbf{1}_C \to B\).
The source isomorphism respects the units. The proof inverts this commutative square,
applies the inverse class formula, and transposes back using naturality of the
adjunction. This gives the section read through \(B \simeq S(N)\) and then through
the image under \(S\) of \(N \simeq [M,N] \to K\).
