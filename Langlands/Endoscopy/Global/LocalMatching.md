# Ordinary local transfer rows and the discriminant ratio

Arthur, *A stable trace formula I*, §4, pp. 61–62, uses a sum over
matching conjugacy classes for a strongly regular transfer row. This module
implements the passage from the local geometric inputs to
`SimultaneousTransfer.Matching` for the orbital integrals of
[LocalOrbital](LocalOrbital.md). The geometry enters through `LocalLocus`,
the chosen finite transversals and the supplied normalized factors. The
construction is conditional on these inputs. It does not compute a
Langlands–Shelstad factor or assert local existence of transfer.

`OrbitalInputs` bundles the quotient measures, coherence under translation
and convergence. `StableInputs` additionally requires a single component
and finite transversals of rational classes in each stable class. Its
`orbital` and `classical` are the stable forms. On the source,
`Conjugate` compares two strongly regular points by rational conjugation
inside one component. This relation preserves the component label. It is
reflexive, symmetric and transitive by the group laws. `orbital_conj`
combines the change of variables on the quotient with conjugacy invariance
of the Weyl discriminant.

`LocalLocus.regular` is the set of rows to test on the auxiliary group.
`image` specifies which source points match each target point. `Classes`
picks exactly one representative in each rational class in that locus,
across all components. `Factors` specifies values supported exactly on
matching pairs and constant on each rational source class. In particular
the target rows need not have images. `empty_row` proves that an empty
matching locus forces a zero row.

`sum_independent` matches the two finite transversals by rational conjugacy.
Coverage yields a map and uniqueness on each side proves it is bijective.
The normalized factors and the source orbital forms are unchanged by this
map. `matching` adds the single-point coefficients in the free module on
the source indices. Evaluating the linear combination gives this same sum
by `row_eq_sum`.

Write \(d_A(p)=|D^A(p)|_v^{1/2}\) and likewise for \(B\). In the
[transfer-factor conventions](../../../notes/endoscopy/transfer-factor-conventions.md)
the factor \(\Delta^\flat\) in normalized coordinates omits the
Langlands–Shelstad term \(\Delta_{IV}\). `Factors.full` includes it as
\[
  \Delta(q,p)=\Delta^\flat(q,p)\,d_A(p)/d_B(q).
\]
`row_classical` multiplies the classical sum by \(d_B(q)\) and cancels
this nonzero denominator term by term. Thus `classicalMatch_iff` proves
that the identity \(SO_q(g)=\sum_p\Delta(q,p)O_p(f)\) for every row is
equivalent to matching normalized orbital integrals. The quotient measures
are held fixed through this conversion. The effect of a separate change of
quotient measure on each integral is given by
`Measures.normalized_rescale` in `LocalOrbital`.
