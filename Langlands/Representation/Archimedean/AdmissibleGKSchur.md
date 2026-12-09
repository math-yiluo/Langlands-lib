# Schur's lemma for admissible `(𝔤, K)`-modules

`IsIrreducibleGKModule.exists_eq_algebraMap_of_commute` identifies an endomorphism
that commutes with the compact and Lie algebra actions with a scalar in
`Module.End ℂ V`. The hypotheses are irreducibility, admissibility in the sense of
`IsAdmissibleGKModule`, finite-dimensional compact orbit spans for all vectors,
and continuity of the scalar orbit maps for every complex-linear functional.

The proof uses the compact orbit spans as the finite-dimensional invariant
subspaces required by `GKModuleDensity.exists_eq_scalar`. That theorem uses
admissibility to find a nonzero finite-dimensional subspace stable under the
endomorphism, on which it has a complex eigenvalue. Its eigenspace in the full
module is stable under both actions and equals the whole module by irreducibility.
Linear map extensionality gives the stated equality with the scalar algebra map.

Borel–Wallach, *Continuous Cohomology, Discrete Subgroups, and Representations of
Reductive Groups*, 2nd ed. (2000), 0.2.4–0.2.5, printed pp. 3–4, gives the
admissibility setting and the scalar character consequence. Source
`borel-wallach-2000-continuous-cohomology-2nd-ed`, PDF SHA-256
`05a054dba5e4c3a8e2098248b2a91cc3b0863af009ffa93806e748ad7a95e142`.
Wallach, *Real Reductive Groups I* (1988), 0.5.2, printed p. 11, gives the
scalar endomorphism conclusion via Dixmier's lemma for a countable-dimensional
space. The Lean proof obtains its eigenvalue from admissibility. Source
`wallach-1988-real-reductive-groups-i`, PDF SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
