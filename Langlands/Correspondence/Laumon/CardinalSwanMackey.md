# Mackey decomposition for the cardinality Swan conductor

The equivalence `Langlands.Henniart.Laumon.coinducedActionMackeyEquiv`
uses group homomorphisms \(i:D\to G\) and \(j:H\to G\), with \(j\) injective.
The map \(s:T\to G\) represents the double cosets \(i(D)\backslash G/j(H)\).
For an additive action \(A\) of \(H\), the equivalence expresses the
restriction to \(D\) of the coinduction of \(A\) along \(j\) as a product.
The factor at \(s(t)\) coinduces from the subgroup
\(D_{s(t)}=\{d\mid s(t)^{-1}i(d)s(t)\in j(H)\}\), acting on \(A\) by
\(d\mapsto j^{-1}(s(t)^{-1}i(d)s(t))\).

## Construction

A coinduced element is an equivariant function \(b:G\to A\). Restricting
it to the functions \(d\mapsto b(s(t)^{-1}i(d))\) gives the product
coordinates. To invert the map, express each \(g\) as
\(j(h)s(t)^{-1}i(d)\) and let the value at \(g\) be the value at \(d\) in
the \(t\)-th factor, acted on by \(h\). The representation \(s\) determines
\(t\) uniquely. If two decompositions with the same \(t\) use \(h,d\) and
\(h',d'\), then \(dd'^{-1}\in D_{s(t)}\) and the associated element of \(H\)
is \(h^{-1}h'\). The equivariance condition on the factor therefore makes
the assigned value at \(g\) independent of that choice. Right translation
by \(D\) commutes with the coordinate maps.

## Swan conductor

`coinducedActionMackeyFixedEquiv` restricts the equivalence to the
\(P\)-fixed elements for any subgroup \(P\le D\). If the carrier of \(A\)
is finite and \(j(H)\) has finite index, the coinduction and each factor have
finite carriers. For a finite index set \(T\), both carrier cardinalities and
fixed-element cardinalities multiply over its factors. Each fixed-element
set contains zero, so the logarithm of their quotient is a sum of the
corresponding logarithms.

When \(D\) is the absolute Galois group of a nonarchimedean local field, put
\(P=G_D^t\) at each positive upper index. With integrability of the summand
integrands, the finite sum passes through the integral. The resulting equality
is `absoluteCardinalSwan_mackey`. The theorem
`integrable_absoluteCardinalSwanIntegrand` gives this integrability for a
finite discrete absolute-Galois action by the finite-level sum formula.

## Source

The construction is the equivariant-functions form of Mackey's double coset
formula. Serre gives it for finite groups and induced linear representations
as a direct sum over the double cosets. A finite product here uses the same
orbitwise decomposition, with fixed-element counts for the cardinality
conductor. [J.-P. Serre, *Linear Representations of Finite Groups*, §7.3,
Proposition 22, printed pp. 58–59](https://doi.org/10.1007/978-1-4684-9458-7).
