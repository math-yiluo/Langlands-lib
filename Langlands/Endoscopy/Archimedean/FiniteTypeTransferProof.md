# Combining the spectral projections

`Langlands.Endoscopy.Archimedean.CompactTransfer.finiteTypeTransfer` proves
`FiniteTypeTransferStatement` from
`Langlands.Endoscopy.Archimedean.FiniteTypeTransfer`. The argument implements
the support and simultaneous lifting steps of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4–5,
pp. 461–464 (`moeglin-waldspurger-2016-twisted-stabilization-1`), under the
stated trace model hypotheses. It imports four proof modules and uses
`compactTransferReduction` from `CompactTransferProof`; `PW.weylTruncation`
and the lemmas `Levi.values_injective`, `Levi.values_project_mem` and
`Levi.values_project_notMem` from `WeylTruncationProof`; the lemmas
`Levi.Characters.mem_eigenSpan_iff` and `Levi.ParameterMap.finite_fibre` from
`SpectralRowsProof`; and `compactInterpolation`, `Interpolation.comparison`
and `SupportLink.comparison` from `CompactInterpolationProof`.

1. `TraceModel.preserves` applies `mem_eigenSpan_iff` (with the identity as
   transform) to each Weyl translate of an evaluation: the resulting finite
   sums preserve spectral types. `TraceModel.allows` then takes the cuts in
   the image from the last clause of `PW.weylTruncation`, and
   `TraceModel.realize` identifies these cuts with the projected families
   `TraceModel.cut` by injectivity of the family evaluations
   (`Levi.values_injective` and the two evaluation lemmas for
   `Levi.project`).
2. `TraceModel.comparison` composes `Interpolation.comparison` with
   `SupportLink.comparison`, giving both compact and spectral bounds on each
   ordinary model. For stable coordinates, `StableModel.comparison` applies
   the second half of `compactInterpolation` with the identity on auxiliary
   orbits, whose fibres are singletons, using the vanishing implication
   `StableModel.projection`.
3. `combined_allows` chooses the cuts componentwise. In
   `combined_comparison`, to combine the forward bounds, pull a finite set
   of tagged compact types back along each component inclusion and take the
   finite union of the resulting spectral bounds. For the reverse bounds
   take the union of the tagged compact sets. Its preimage in each component
   is exactly that component's set, so the independently chosen
   representatives form a bounded source test.
4. Apply `mem_eigenSpan_iff` again to the transferred stable evaluations.
   This yields rows with finite support in one ambient orbit, whose orbit
   map is `(j d).orbit`. These orbit maps have finite fibres by
   `ParameterMap.finite_fibre`. Thus `compactTransferReduction` gives all
   three compact type conclusions of `Control`.
5. To prove the projection identity itself, realize the same cut on each
   component with `TraceModel.realize`. Each term in a given row is
   preserved when its ambient orbit belongs to the cut. Otherwise every term
   vanishes. Both cases hold simultaneously for every datum and coordinate.
