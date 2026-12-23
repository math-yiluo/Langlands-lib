# Polynomial identities on smooth Hom spaces

Let \(\pi\) be an irreducible unitary Hilbert representation of a real
reductive group \(G\), and \(E\) a finite-dimensional complex representation
with continuous coefficients. Write \(V=\pi^\infty\).
`exists_monic_of_smoothAdjointTests` gives a monic polynomial annihilating
an endomorphism \(T\) of \(\operatorname{Hom}(E,V)\) when \(T\) commutes
with the \(G\)-action and every polynomial in \(T\) belongs to
`smoothAdjointTests`. This applies in particular to the Hom Casimir once
its equivariance is established, by `aeval_mem_smoothAdjointTests`.

The construction `smoothCompactAction` restricts the action on smooth
vectors to the maximal compact subgroup \(K\). The inclusion into the
Hilbert representation is an injective intertwiner, so compact admissibility
passes to this restriction by `IsAdmissibleGKModule.of_injective`.

For `exists_monic_on_smooth_line`, use
`RealReductiveGroup.isAdmissible_of_isIrreducible_isUnitary` and choose a
nonzero \(K\)-finite vector by `topologicalClosure_inf_kFiniteVectors`
applied to the entire Hilbert space. Its \(K\)-orbit span is a
finite-dimensional representation with continuous coefficients and lies
in \(V\) by `kFiniteVectors_le_smoothVectorsFrechet`. Applying
`exists_monic_on_linHom` to that span and its inclusion into \(V\) gives
a monic \(p\) with \(p(T)\) zero on all maps into the chosen line.

Finally, equivariance passes from \(T\) to \(p(T)\) by
`map_aeval_apply_of_intertwines`. The extension argument
`eq_zero_of_smoothAdjointTests` gives the identity on all smooth maps.
