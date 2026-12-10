# Haar invariance and the Jacobian in Lie algebra coordinates

The real trace pairing `Re tr(XY)` is invariant under conjugation and under simultaneous
adjoint on both factors. On a Lie subspace stable under adjoint it is nondegenerate, since
`Re tr(XX*)` vanishes only at zero. In the graph coordinates it is invariant under both
components of the extension. `isMulRightInvariant_extension` applies the adjoint criterion
of `AdjointHaar` with this form to obtain right invariance of the Haar measure.

For a unitary parameter in the odd component, `Re tr(XY*)` is invariant under the odd
adjoint action and has nonvanishing diagonal on nonzero vectors. The fixed space of the
odd adjoint at a regular parameter is the torus Lie algebra computed in
`TwistedWeylGeometry`. Applying `transverseDet_eq_abs_coeff` then identifies the absolute
Weyl denominator with the claimed absolute characteristic coefficient. The real operator
in the original Lie coordinates is `1 + κ.twistLinear u`, where the compact algebra
involution acts by adjoint. The nonzero determinant assertion holds at every regular odd
parameter.

Write `𝔤` for the real Lie algebra of `GL_n(ℂ)`, `𝔨` for the Lie algebra of `U(n)`,
and `𝔱` for the torus Lie algebra. At a regular parameter `𝔱` is the Lie algebra
of the twisted centralizer. Waldspurger's Weyl discriminant uses the quotient by
this Lie algebra, which gives `𝔤/𝔱` for the full group and `𝔨/𝔱` for the compact
group. The normal Jacobian of Clozel and Labesse is the determinant on `𝔤/𝔨`.
The odd adjoint preserves `𝔨`, so the filtration `𝔱 ⊆ 𝔨 ⊆ 𝔤` gives the absolute
determinant on `𝔤/𝔱` as the product of the absolute determinants on `𝔨/𝔱` and
`𝔤/𝔨`.
