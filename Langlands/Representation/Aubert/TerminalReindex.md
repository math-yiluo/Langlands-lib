# Changing the ordered set of cuts

`Langlands.Aubert.CutComplex.Diagram.ReindexComparison` compares two diagrams
whose index types are order isomorphic. It gives a linear equivalence on each
term, commuting with all transition maps. The two diagrams can have index and
carrier types in different universes.

This construction applies the generator description in `TerminalPresentation`
to the elementary change of variables given by the order isomorphism. On an
outgoing relation the missing indices correspond bijectively. Filtering the
image subset by the strict order selects the images of exactly the earlier
indices, so all insertion signs are preserved. The compatibility of the term
maps then gives `outgoing_eq`.

For presentations in the same degree, `exists_equiv` gives a linear equivalence
of the quotients carrying every generator to its corresponding generator.
The forward and inverse maps descend separately using `outgoing_eq`, the
second time transporting the family of inverse term maps along the bijection
on finite subsets. The two composites are the identities by extensionality
on generators.
