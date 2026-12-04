# Finite local occurrences in the canonical quotient realization

`Langlands.Automorphic.DiscreteHeckeIsolation.exists_canonicalRealizationLocalIntertwiner`
restricts the injective form-class map of a cuspidal operator realization
to the actual local points of \(\mathrm{GL}_{r+1}\) at a finite place.
Its range lies in `cuspidalRealizationClosure`.
`exists_canonicalPresentedLocalIntertwiner` restricts this map further
to the finite local component of a supplied spectral presentation.

These are internal consequences of `HasCanonicalRealizationCompletion`
and the defining inclusion of a local realization in the full
realization. The same local inclusion is used on the positive quotient
in `presentedLocalComponentHilbertOccurrence`.

Lean composes the finite matrix action with `localGLHomeomorph` to
obtain the action of the local points. The inverse chart in
`canonicalL2LocalAction` cancels this chart, giving equivariance for
the adelic place inclusion. The range is contained in its closure.
The second map is the composite with `localSubspaceInclusion`, which
is itself injective and equivariant in the same chart.

`canonicalPresentedLocalEquivOfIsotypy` applies the local isotypy
property of the closure to the presented component. Transport through
the chart preserves smoothness and irreducibility. Irreducibility
supplies a nonzero vector, so the injective intertwiner is nonzero and
the isotypy property gives an equivariant linear equivalence.

`hasCanonicalRealizationCornerCharacter` pulls a Hecke corner character
of the closure back to the full realization. The inclusion of the
presented component induces an injective map on fixed vectors.
`smoothPartFixedVectorsEquiv` lifts the resulting nonzero fixed vector
to the smooth part, and `Hecke.HasCornerCharacterOn.of_injective`
transfers the character through the form-class map.
