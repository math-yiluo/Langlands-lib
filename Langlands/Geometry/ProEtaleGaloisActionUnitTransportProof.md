# The Galois action by unit transport

The theorem `galoisActionUnitTransport` proves `GaloisActionUnitTransportStatement`
in `Langlands.Geometry.LambdaAdicRealization`. Let \(g:Y\to X\) be the finite étale
Galois cover of separated finite-type schemes over a field of prime characteristic
different from \(\ell\). For a group element \(a\), write \(s=\rho(a)\). On bounded
constructible pro-étale complexes with \(\overline{\mathbf Q}_\ell\)-coefficients,
the action of \(a\) is the composite

\[
 Rg_* Lg^* \xrightarrow{Rg_*\eta^s Lg^*} Rg_* Rs_* Ls^* Lg^*
 \xrightarrow{\sim} R(g\circ s)_* L(g\circ s)^* = Rg_* Lg^*.
\]

## Restriction to bounded constructible complexes

The comparison `boundedConstructibleUnitTransport_app_hom` works for any
factorization \(g\circ s=h\) in the same category of schemes. It identifies the
underlying morphism of the bounded constructible transport at a complex \(M\)
with `derivedUnitTransport` at its underlying derived object. Substitution for
\(h\) makes the final transport of objects an identity. The proof then compares
the three factors using the following results from `WeilConjectures`.

1. `boundedConstructibleLowerStar_map_hom` and
   `boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom'` give
   the derived direct image of the ambient adjunction unit.
2. For the direct-image composition map, `lowerStarComp_hom_app_hom` applies
   `boundedConstructibleLowerStarCompOfEq_hom_app_hom` to the reflexive
   factorization. Unfolding the comparison isomorphisms gives the same
   conjugate of the pullback composition isomorphism as in
   `rightDerivedLowerStarComp`.
3. `boundedConstructibleUpperStarComp_inv_app_hom` identifies the inverse
   pullback composition map with its ambient counterpart. Taking its direct
   image gives the last factor in `derivedUnitTransport_rfl`.

## Application to a covering transformation

The relation \(g\circ s=g\) makes the composite finite and étale.
`IsFinite.of_comp` and `Etale.of_comp` give these properties for \(s\) itself.
Thus this comparison uses only the relation over \(X\) for each element,
without a separate use of the multiplication law or the Galois condition.

Equality of natural transformations can be checked on the underlying morphisms
at every object of the full subcategory. By `boundedConstructibleGaloisAction_app_hom`
and the comparison above, it remains to identify the ambient action with the
ambient transport. The package theorem `derivedUnitTransport_eq_derivedGaloisAction_app`
applies with the same element \(a\) on both sides. Its inputs are
`unitTransportHomotopyCompatible` and the module-level equality
`galoisAction_eq_unitTransport`.
