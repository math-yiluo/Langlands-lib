# Varying the auxiliary test in adelic tensors

For a `KPTraceCoverData` and a component at a finite place $v$, `varyLinear`
replaces the linear factor at $v$ by a rescaled Schwartz–Bruhat test.
`varyCover` replaces the cover factor using the anti-genuine projection,
the identification with the determinant-twisted group and a rescaling.
The two scales are arbitrary nonnegative reals. All other factors remain
fixed.

`auxiliaryFamily` proves `AuxiliaryFamilyStatement`. Starting with
`kpTraceTensorFactors`, each of the two resulting adelic tensor families
is complex-linear in the local test, consists of continuous compactly
supported functions and realizes local conjugations by global ones.
The assertion concerns the tensors before the split and central averages.
No matching of arbitrary replacements is asserted.

This is the specialization of `kpTraceEquivariantTensor` needed to study
traces by varying an auxiliary test. The local linear factor uses
`KPTraceEquivariantFamily.scale`. For the covering factor,
`isHomeomorph_twisted` identifies the local topologies and centrality of the
coefficient group gives `KPTraceEquivariantFamily.projected`.
`varyFactors` verifies that the restrictions on the tails of the two
products survive a change at one place, and
`kpTraceSelectedFactor_genuine` gives the required transformation rule
there. The resulting `restrictedLinear` and `restrictedCover` identities
supply both product formulas and compact support for the adelic tests.
Finally `varyCover_projected` records that projecting the input again
does not change the factors, by idempotence of anti-genuine averaging.
