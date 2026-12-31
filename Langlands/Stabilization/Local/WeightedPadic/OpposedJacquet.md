# Opposite Jacquet spectra on cuspidal tests

`OpposedReduction` is an internal implication for the dimension filtration in
`TraceImageDescent`. It states that the tempered trace criterion, twisted density,
the graded Mackey formula, `LeadingComparison` and `OpposedExponents` together
imply `CuspidalSeparationStatement`. This file states the implication and the two
comparison hypotheses.

For a central rational point $z$ of a source $N$, `centralSpectrum N z s` is the
algebraic sum of generalized eigenspaces for the transpose of left translation
on tests, with eigenvalues in $s$. A pair of charts from $M$ with Levi source
$N$ satisfies `SameLevi` when the composite embeddings into $M$ agree and their
twisting origins agree. The radicals may differ.

* `OpposedExponents` asks, for each proper chart $Q$ between sources with
  admissible characters, for a second chart $R$ with the same embedded Levi and
  origin and a single $z$ working for every irreducible tempered input. The
  normalized Jacquet trace for $Q$ must be a sum of a tempered trace combination
  and terms with eigenvalues of modulus less than one. For $R$ the eigenvalues
  must have modulus at least one. The motivation is to take the opposite
  parabolic and a point contracting the radical of $Q$. Only the stated
  spectral bounds and `SameLevi` are required of these choices.
* `LeadingComparison` compares the two normalized Jacquet traces of an induced
  series at any torus parameter. If the inducing dimension is at most the Levi
  dimension and `SameLevi` holds, their difference must belong to `Graded.lower`,
  the span of inductions of covariant distributions from smaller dimensions.
  This formulation is motivated by the terms in the geometric lemma which
  transport the entire Levi. Those terms should agree for both restrictions.

The reason to combine these conditions is that restriction of distributions to
an invariant test space preserves the generalized eigenvalue bounds. When the
restrictions agree on cuspidal tests, disjointness of the contracting and
noncontracting spectra can then remove the contracting terms. This gives a way
to look for a tempered lift at each step of the dimension filtration.
