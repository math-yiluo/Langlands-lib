# Geometric components and coefficient conjugation

`Langlands.GroupScheme.GaloisPoint.pointComponents` proves
[`PointComponentsStatement`](PointComponents.md). Let \(G\) be a commutative
group scheme locally of finite type over a field \(k\). Put \(K=\bar k\),
\(H=G_K\) and write \(c:G(K)\to B\) for the quotient by the image of
\(G^0(K)\). The proof identifies \(B\) with the set of connected components
of \(H\) and keeps the group law on \(B\) throughout.

## Comparing the two quotients

`map_neutralInclusion_range` uses the inverse of `baseChangeCoeffEquiv`
to view coefficient points in \(G(K)\) as sections of \(H\) over \(K\).
The pullback \(i:(G^0)_K\to H\) is an open and closed immersion with
connected source, since \(G^0\) is geometrically connected.
`IdentityComponent.FiniteType.range_eq_identitySet` therefore identifies
its range with the identity component of \(H\). By
`mem_rationalIdentityKernel_iff_lift`, a section belongs to
`rationalIdentityKernel H` precisely when it factors through \(i\).
Naturality (`baseChangeCoeffEquiv_map`) translates such a lift in either
direction into a preimage under `neutralInclusion`.

`QuotientGroup.congr` now gives a group isomorphism from \(B\) to
`ComponentPointQuotient H`. Composing with `componentPointQuotientEquiv H`
gives a bijection \(e:B\simeq\pi_0(H)\). The latter equivalence uses
translation by the inverse of one section to test equality of components,
and the existence of a \(K\)-point on every component over the algebraically
closed field \(K\). By construction \(e(c(x))\) is exactly the component of
the section corresponding to \(x\). The projection \(c\) is surjective by
`QuotientGroup.mk'_surjective`.

Quasi-compactness, when assumed, passes to \(H\) by base change.
`finite_componentPointQuotient_of_quasiCompact` gives finiteness of the
section quotient, since it embeds in the compact discrete component space.
The group isomorphism then gives finiteness of \(B\).

## The action on the quotient

Let \(P_g\) be the permutation `coefficientComponents` of \(\pi_0(H)\)
induced by the semilinear scheme automorphism for \(g\in\mathrm{Gal}(K/k)\).
`geometricPointComponent_smul` combines `coefficientComponents_pointComponent`
with `baseChangeCoeffEquiv_rationalConjugate` to obtain
\(e(c(g\cdot x))=P_g(e(c(x)))\).

Define \(g\cdot a=e^{-1}(P_g(e(a)))\) on \(B\). The preceding equality
makes \(c\) equivariant. Since \(c\) is a surjective homomorphism,
`Function.Surjective.mulDistribMulAction` transfers the action laws and
preservation of multiplication and the unit from \(G(K)\) to \(B\).
`MulDistribMulAction.toMulAut` packages this action as a homomorphism
\(\rho:\mathrm{Gal}(K/k)\to\mathrm{Aut}(B)\). The formula for the action
gives \(e(\rho(g)a)=P_g(e(a))\) for every \(a\). This argument requires
neither smoothness nor affineness of \(G\).
