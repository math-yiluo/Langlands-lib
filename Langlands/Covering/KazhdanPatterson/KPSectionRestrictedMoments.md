# Spectral moments on a closed invariant subspace

Work in `Langlands.KazhdanPatterson.KPArchRadial.ProductAssembly` with an
isometric adelic action with continuous orbits, a scaled archimedean power
family, and a varying local section as in `KPSectionAdelicMoments`.

* `HasLevelSmoothing` requires the initial power together with each compact
  open finite level projection to act on a given invariant subspace by a
  Hilbert–Schmidt operator.
* `HasSectionTrace` gives, for each selected input and each moment, a
  trace-class integral on the ambient space with the prescribed scalar
  normalization, image in the chosen subspace, and trace realized on the
  specified automorphic quotient.
* `HasSectionModel` means that occurrences of an irreducible admissible
  local representation separate operators on the given invariant summand.

`HasSectionTrace.restrict` identifies the restricted integral by applying
the inclusion to its Bochner integral. The range hypothesis gives equality
of traces by `trace_on_subspace`.

`restrictedSectionMoments` assumes a Hilbert sum inside the subspace whose
summands have local models in the ambient space. The maps on each summand
agree in the two realizations, so `occurrences_comap` transfers separation.
Smoothing gives the trace-class level condition by `levelAction_traceClass`.
With the product and section extension hypotheses, the restriction result
now permits the application of `sectionMoments_of_products`.

`discreteSectionMoments` starts instead with a closed invariant space
containing the images, smoothing on its closed invariant subspaces and
local models on its irreducible subrepresentations. The common discrete
family from `exists_sectionSpectrum` captures all the images by
`IsSectionSpectrum.integral`, with the normalization absorbed into the
integrand. Applying `restrictedSectionMoments` to the closed span produces
the moment expansion there. These are internal reductions using Hilbert
space restriction and the discrete part of an isometric action.
