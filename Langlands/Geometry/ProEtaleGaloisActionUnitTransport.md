# The derived Galois action on bounded constructible complexes

Let \(k\) be a field of prime characteristic different from the prime \(\ell\).
Let \(g:Y\to X\) be a finite étale surjective morphism of separated finite-type
\(k\)-schemes with a Galois action \(\rho\) of a finite group \(\Gamma\) over
\(X\). All the complexes have \(\overline{\mathbf Q}_{\ell}\)-coefficients
in the pro-étale formalism. For \(a\in\Gamma\), the map \(s=\rho(a)\) satisfies
\(g\circ s=g\). The definition `overEndOfComp` regards \(s\) as a morphism
over \(k\).

`boundedConstructibleGaloisAction` restricts `derivedGaloisAction` to the
bounded constructible subcategories. The morphism
`boundedConstructibleUnitTransport` first applies the unit for
\(s^*\dashv Rs_*\) to the pullback along \(g\), then composes the direct and
inverse images.

\[
 Rg_*g^*
 \xrightarrow{Rg_*\eta^s g^*} Rg_*Rs_*s^*g^*
 \xrightarrow{\ \sim\ } R(g\circ s)_*(g\circ s)^*
 = Rg_*g^* .
\]

`GaloisActionUnitTransport` states that these two natural transformations
agree for every group element. `GaloisActionUnitTransportStatement` quantifies
over \(\ell\).

This is the bounded constructible counterpart of the WeilConjectures
comparison `derivedUnitTransport_eq_derivedGaloisAction_app`. In that comparison
the underived equality is `galoisAction_eq_unitTransport` for pro-étale module
objects. The adjunction and composition maps in the bounded constructible
formulation are those for \(\overline{\mathbf Q}_{\ell}\) in
`BoundedConstructibleLowerStarDeligne` and its imports.
