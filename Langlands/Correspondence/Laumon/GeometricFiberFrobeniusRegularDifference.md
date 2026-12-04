# The Frobenius difference is epic for the regular condensed module

Let \(p\colon\bar X\to X\) be the geometric-fibre map for a scheme \(X\) over a
finite field \(k\), and let \(M=\Lambda_X\) be the regular condensed
\(\overline{\mathbf Q}_{\ell}\)-module for a prime \(\ell\).
`Langlands.Henniart.Laumon.transportAutSubIdEpi_geometricFiber_regular` proves
that the transported geometric Frobenius on \(p_*p^*M\) minus the identity is
an epimorphism. The transported automorphism and the subtraction are those of
`IsoAlgebra.TransportAutSubIdEpi`.

Every pro-étale test object \(V\) is covered by \(V\times_X\bar X\), since \(p\)
is weakly étale, quasi-compact and surjective. An affine open cover of
\(V\times_X\bar X\) refines this cover by affine test schemes \(W\) that map to
\(\bar X\) over \(X\). Such a map gives a morphism \(W\to\operatorname{Spec}\bar k\)
over \(k\), hence a section of \(\bar W\to W\). On each such \(W\), the regular
[section comparison](GeometricFiberFrobeniusRegularSections.md) identifies the
sheaf difference with \(b\mapsto b\circ\operatorname{Fr}-b\) on locally finite
continuous functions on \(\bar W\). The [continuous primitive theorem](../../AlgebraicGeometry/GeometricFiberFrobeniusAdicPrimitive.md)
gives a solution on \(\bar W\). The covering criterion turns these lifts into
an epimorphism of abelian sheaves.

The comparison is additive, so the identified difference is conjugate to the
underlying morphism of the desired module difference. The faithful forgetful
functor reflects epimorphisms.
