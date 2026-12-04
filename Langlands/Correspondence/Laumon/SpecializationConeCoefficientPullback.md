# Compatibility of specialization cone exchanges with coefficient change

Consider the specialization unit associated to maps \(i:S\to T\) and \(j:G\to T\), and
compatible self-maps of these schemes with an isomorphism on \(T\). The geometric pullback
exchange on the derived cone triangle commutes with the restriction-of-scalars exchange
on the third vertex, up to the canonical commutations of restriction and pullback on
\(T\) and \(S\). This is `specializationConeRestriction_mixed_hom₃`.

The ordinary comparisons in the squares of \(i\) and \(j\) are compatible by
`comapUpperStarIso_comp_upperStarSquareComparison`. The corresponding comparisons of derived
pullbacks and restrictions have the specified values on cochain complexes. The mixed pasting
law for derived unit cones gives the commutation on the third vertex. It uses the equality
between `genExchange` and the exchange defined with the computation unit on all complexes.

For weakly étale \(j\), the restriction exchange on the cone triangle is invertible. Inverting
the commutation isomorphisms and applying the converse cube of mates along the coefficient
adjunctions gives `specializationConeExtendScalars_mixed_hom₃`. The two pullback comparisons
in this cube are the canonical comparisons for arbitrary derived extensions of scalars.
