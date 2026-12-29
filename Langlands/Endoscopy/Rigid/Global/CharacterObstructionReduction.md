# Testing the extension obstruction on finite Galois groups

`LevelFirst.characterObstruction_of_extension` deduces
`CharacterObstructionStatement` from two arithmetic hypotheses,
`LatticeNormExtensionStatement` and `GeometricNormExtensionStatement`.
The first yields an extension up to a norm over a single field. The
second removes the norm when the first step works over every field
above a fixed splitting field.

## Inflation of the test cochain

Use the resolution \(X\hookrightarrow Y\twoheadrightarrow M\) by the
relations and the free lattice on the finite character module. Write
\(\rho:\Gamma_F\to G=\operatorname{Gal}(E/F)\) for restriction, and
suppose \(B\) is an action of \(G\) on \(Y\) inducing the given action
of \(\Gamma_F\). Given \(b:G\to Y\) and \(d:G^2\to X\) with
\[
  i(d(g,h))=b(g)+B(g)b(h)-b(gh),
\]
`CharacterLift.ofFinite` uses \(b\circ\rho\) as its cochain. This
function is locally constant because the kernel of restriction is open.
Applying the presentation map to the identity kills the left side,
giving the crossed homomorphism identity in \(M\).
`CharacterLift.boundary_ofFinite` identifies the boundary in \(X\)
with \(d\circ(\rho,\rho)\) by injectivity of the inclusion.

## Descent and extension

For a fixed adelic point \(u\) on the relation lattice, let
\(p=\operatorname{classMap}(u)\) be the induced map to geometric idèle
classes. It is equivariant by `fixedU_eval_action`. Choose any finite
Galois \(E/F\) containing the field of the index. The kernel of
restriction acts trivially on both lattices. Thus the two actions are
constant on restriction fibres and descend using a section of \(\rho\).
The values of \(p\) are fixed by this kernel, so `exists_upClass`
supplies values in \(C_E\). Injectivity and equivariance of `upClass`
make them an equivariant homomorphism \(q:X\to C_E\).

Assume that every character lift has vanishing obstruction at \(u\).
For \(b,d\) as above with \(b(1)=0\), apply this assumption to the
inflated lift. The resulting geometric coboundary trivializes the
inflation of \(q(d)\). The formula for \(i(d)\) at \((1,g)\) and
\((g,1)\) shows \(d\) vanishes on both axes. Therefore
`descend_class_change` applies and \(q(d)\) is a coboundary in \(C_E\).
This is precisely the test in the finite lattice hypothesis.

Compose the resulting extension with `upClass` to get the required
extension up to a norm for each \(E\). Multiplication by \(|M|>0\)
carries \(Y\) into \(X\) by `timesCard`. The geometric norm hypothesis
therefore gives an exact equivariant extension of \(p\). Finally,
`fixedC_eq_one_iff_extension` turns this extension into triviality of
the cokernel class represented by \(u\).
