# The real parabolic Lie algebra and the compact Lie algebra

For a real parabolic pair, `realParabolicLie` embeds the sum of its Levi and
nilradical in the ambient real Lie algebra. The bracket respects that sum
because the Levi is a Lie subalgebra and the nilradical is an ideal. The
complexification gives `complexParabolicLie`. The real Iwasawa sum with the
compact Lie algebra extends to the complexified Lie algebras by linearity.
`realParabolicPBWRestriction` then applies PBW to identify left equivariant
maps on the ambient enveloping algebra with those on the compact enveloping
algebra, with covariance along the intersection. This provides the Lie
algebra restriction in Vogan, *Representations of Real Reductive Lie
Groups*, Proposition 6.3.5.
