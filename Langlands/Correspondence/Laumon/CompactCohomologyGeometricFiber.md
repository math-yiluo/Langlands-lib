# Condensed compactly supported direct image on the geometric fibre

`compactSupportWeaklyEtaleBaseChangeIso` compares the two composites associated
to a pair of cartesian squares relating compactifications. The projections on
the compactifying schemes and on the targets are weakly étale. The two
compactifications may be over different fields of positive characteristic
different from ℓ. The functors act on bounded constructible complexes with
condensed `PadicAlgCl ℓ` coefficients.

The proof uses `rightDerivedLowerShriekOfCompactificationBaseChangeIso` on
the ambient derived categories. The lower shriek restricts along the
bounded constructible inclusion. Exactness identifies the derived pullback
with levelwise pullback. By full faithfulness of the inclusion, the resulting
comparison gives the isomorphism on bounded constructible complexes.

`compactSupportGeometricFiberIso` applies this construction to a separated
finite-type scheme over a finite field `k`. The morphism `Spec k̄ → Spec k` is
weakly étale because `k̄` is ind-étale over `k`. The proof pulls back the
compactification along this morphism, applies the weakly étale comparison to
the open and proper squares, and uses compactification independence on the
geometric fibre. The resulting natural isomorphism identifies the pullback
of the condensed compactly supported direct image to `Spec k̄` with
`geometricFiberLowerShriek` applied to the pulled-back complex.
