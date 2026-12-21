# Frobenius and changes of representatives on integral cosets

Let \(E/F\) be a finite Galois subextension of the inertia fixed field
of a nonarchimedean local field. Let \(M\) be a smooth integral model
of an affine \(F\)-group \(G\) with connected special fibre. Write
\(U_F\) and \(U_E\) for its groups of integral points. Suppose an
isomorphism \(e:G_E\to G'\) extends to an isomorphism of the extended
model with a model \(N\) having integral subgroup \(U'\).

For a generator \(\sigma\) of the Galois group, the module constructs
`FiniteIntegralCosets.frobeniusLift` in the sense of
`TranslationLattice.FrobeniusLift`. The construction allows a left
translation by \(a\in G'(E)\), for instance when the chosen orbit
representative upstairs is the translate by \(a\) of the scalar
extension of the one downstairs. The two translation lattices are
assumed given with common parameter group \(\Lambda\). Their point maps
\(t,t'\) must satisfy
\[
  a e(t(\lambda)_E) = t'(\lambda)a
  \qquad(\lambda\in\Lambda).
\]

## Construction

The map \(g\mapsto a e(g)\) gives an equivalence
\(j:G(E)/U_E\to G'(E)/U'\). Indeed, in testing equality of two
cosets the left factors \(a\) cancel, and \(e\) identifies the integral
subgroups by `IntegralModel.Iso.map_integralPoints`.

Conjugate the Galois action of `FiniteIntegralCosets` by \(j\), and
compose scalar extension with \(j\). Then the action of \(\sigma\)
raised to \([E:F]\) is the identity by the order of the Galois group.
The composite embedding is injective and its image is precisely the
fixed set by finite integral coset descent. The displayed compatibility
gives equivariance of the embedding. Since Galois automorphisms fix
each scalar extension \(t(\lambda)_E\), the conjugated action commutes
with all translations \(t'(\lambda)\). These are all the lift properties.

Finally, `invariant` reduces invariance of a function on \(G'(E)/U'\)
to equality of its values on the cosets represented by \(a e(\sigma g)\)
and \(a e(g)\). This follows by taking representatives before applying
the equivalence \(j\).
