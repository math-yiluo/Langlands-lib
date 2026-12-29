# Removing a norm correction over all splitting fields

`GeometricAdeles.GeometricNormExtensionStatement` is a norm approximation
criterion for extending homomorphisms of Galois lattices. This file states
the criterion. It arises in passing from finite Tate cohomology to maps
into geometric idèle classes.

Let \(X\hookrightarrow Y\) be an equivariant inclusion of finite free
integral lattices with \(nY\subset X\) for some \(n>0\). Suppose that the
actions factor through \(G_0=\operatorname{Gal}(E_0/F)\) for a finite
Galois extension of number fields inside the chosen algebraic closure.
Write \(C_E\) for the idèle class group of \(E\), and \(C\) for the
geometric idèle class group `ClassGroup F`.

Let \(p:X\to C\) be equivariant. Suppose that for each finite Galois
\(E/F\) containing \(E_0\) there are an equivariant \(f_E:Y\to C\) and
a homomorphism \(v_E:X\to C_E\) such that
\[
  p(x)= f_E(i(x))\,\operatorname{up}_E
    \left(\prod_{g\in\operatorname{Gal}(E/F)}
      g\big(v_E(g^{-1}x)\big)\right).
\]
The action on \(X\) in this product is supplied explicitly with the
condition that it inflates to the given one. The maps \(v_E\) may be
arbitrary and the choices need no compatibility across fields.
The conclusion is that a single equivariant \(f:Y\to C\) satisfies
\(f\circ i=p\).

## Origin of the criterion

The following argument motivates the statement. By fixed class descent
the equivariant maps \(p,f_E\) take values in \(C_{E_0}\). Regrouping the
product by cosets first applies the ordinary idèle class norm from \(E\)
to \(E_0\) to the values of \(v_E\), then the \(G_0\)-norm on
\(M=\operatorname{Hom}(X,C_{E_0})\).

Let \(D\subset M\) consist of maps whose \(G_0\)-norm extends
equivariantly to \(Y\). It contains \(M^n\), by precomposing an
equivariant norm with \(y\mapsto ny\) into \(X\). The restriction image
of equivariant maps is closed. Indeed, on the inverse image of a compact
set of restrictions, the \(n\)-th powers of the values on a basis of
\(Y\) range in compact sets. The power map is proper by compactness of
the norm-one idèle classes and the real modulus decomposition. The
equivariance equations are closed, so the same holds for \(D\) by
continuity of the norm.

The possible corrections in \(M\) whose norm accounts for \(p\) modulo
extendible maps form a coset of \(D\), nonempty by taking \(E=E_0\).
For every open subgroup \(U\subset C_{E_0}\) of finite index, take
\(E\) containing its class field and Galois over \(F\). The inner norm
then places all basis values of a representative in \(U\). The quotient
\(M/M^n\) is a finite product of profinite idèle class power quotients.
Consequently this closed coset meets every neighborhood of the identity
modulo \(M^n\), so it contains the identity. This gives the exact
extension asserted in the statement.
