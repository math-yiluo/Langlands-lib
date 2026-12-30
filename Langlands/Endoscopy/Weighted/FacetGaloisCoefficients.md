# Extending a coefficient automorphism

Let \(l/F\) be a finite extension of nonarchimedean local fields whose
valuative relation restricts to that of \(F\). Write \(K\) for the inertia
fixed field in \(\Omega=l^{\rm sep}\). The lemma `lift_automorphism` in
`Langlands.Endoscopy.Weighted.Facet.GaloisTransport` lifts
\(\sigma\in\operatorname{Aut}_F(l)\) to an \(F\)-automorphism of \(K\)
and a compatible field automorphism of \(\Omega\). The automorphisms preserve
the normalized valuation on \(K\) and the additive valuation on \(\Omega\)
respectively.

## Proof and sources

This is a consequence of the finite unramified coefficient comparisons of
`Langlands.Geometry.Building`. The lemma `valuative` applies
[`galois_isValuativeRingEquiv`](../../Geometry/Building/TameDescent/GaloisActionProof.md).
After rescaling the absolute value on \(l\) to extend the one on \(F\),
uniqueness identifies it with the spectral norm, which is invariant under
\(\sigma\). This rescaling preserves the valuative relation.

For a valuative isomorphism \(s:l\to k\), give \(l\) its \(k\)-algebra
structure via \(s^{-1}\). The degree is one, and
[`localFieldOrder_ringEquiv`](../../Geometry/Building/LocalFieldOrderRingEquiv.md)
gives ramification index one. Give the two overfields of \(k\) their
\(l\)-algebra structures via \(s\). In this tower
[`IsRamificationIndex.inertiaFixedFieldEquiv` and its valuation formula](../../Geometry/Building/TameDescent/FiniteUnramifiedInertiaComparison.md)
give the first lift. The second lift is
[`finiteUnramifiedSeparableClosureEquiv`](../../Geometry/Building/UnramifiedDepth/Finite/CoefficientFields.md).
The same module supplies `inertiaFixedFieldEquiv_commutes` and
`separableClosureEquiv_addValuation`. Specializing to \(s=\sigma\), the
first lift fixes the image of \(F\) by the tower identity.
