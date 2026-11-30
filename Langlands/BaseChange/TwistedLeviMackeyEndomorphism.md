# The descent endomorphisms on the proper induction span

`twistedDistribution_comp_mem_inducedTraceSpan` applies the Jacquet and induction
transfer calculation to an admissible finite-length pair. Its Jacquet module
has finite length, so the resulting induction trace lies in the piece for the
chosen refinement by twisted trace dévissage.

Every generator of the proper induction span comes from a finite-length
relative induction of an irreducible smooth representation.
`leviDescent_comp_mem_inducedTraceSpan` applies the finite-length calculation to
those generators and extends the inclusion by linearity.
`exists_leviDescentEnd` restricts precomposition with the composed test maps to
an endomorphism of the proper induction span. Its range lies in the piece for
the chosen refinement.

This gives the endomorphisms \(i_C r_C\) that occur in Rogawski (1988),
*Trace Paley–Wiener theorem in the twisted case*, Lemma 8.2, using the
unnormalized relative trace transfers.
