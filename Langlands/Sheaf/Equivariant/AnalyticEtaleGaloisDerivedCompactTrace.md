# Derived compactly supported trace along an analytic étale Galois cover

For a finite-deck analytic étale Galois cover of Hausdorff localized analytic
spaces, let both spaces have field-valued geometric point families with
surjective underlying-point projections. Write `T` for ordinary étale
restriction and `Γc` for compactly supported sections of module sheaves.
`etaleGaloisCompactComplexTrace` maps the bounded-below compact complex of `T F`
on the cover to the bounded-below compact complex of `F` on the base. The
coefficient ring is commutative, with module carriers in the universe used
for the analytic site and the point families. The trace uses the unnormalized
deck sum.

Restriction preserves injectives by its exact left adjoint, extension by zero.
The derived composition isomorphism identifies the compact complex of `T F`
with the right derivation of the composite of restriction and compact sections
on the cover. Right derivation of the compact-section deck trace then defines
the map. The factorization of the exact-source comparison identifies the
existing proper pullback with the derived section pullback under this same
isomorphism. Cancellation and additivity give
`etaleGaloisCompactComplexRestriction_trace`. Pullback followed by trace
multiplies the compact complex by the order of the deck group.

`etaleGaloisCompactCohomologyTrace` transports the degree-\(d\) homology
map through the natural comparison between homology of the compact complex
and the \(d\)-th right-derived functor of compactly supported sections.
Additivity of homology gives the same degree law on the cohomology modules
in `etaleGaloisCompactCohomologyRestriction_trace`.

Berkovich, *Étale cohomology for non-Archimedean analytic spaces* (1993),
§5.4, Theorem 5.4.1(d), p. 107, gives the finite constant rank degree law.
The paragraph preceding Remark 5.4.2 on p. 109 describes the induced
compactly supported cohomology trace. Remark 5.4.2(ii) identifies the
étale trace of sheaves with the extension-by-zero adjunction counit.
The construction here derives the compact-section deck trace for finite
Galois covers using exact restriction and the derived composition comparison.
