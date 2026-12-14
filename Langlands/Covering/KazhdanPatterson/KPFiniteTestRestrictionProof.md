# Compressing an ambient product of local tests

`kpFiniteTestRestriction` proves `KPFiniteTestRestrictionStatement`. For the two unitary actions, the adjoint of the intertwiner $j$ intertwines in the reverse direction. Thus both maps send fixed vectors to fixed vectors, and orthogonality of the projection error gives $P'j=jP$. This argument is recorded as `kpFixedProjectionIntertwines`.

At each place, separation by occurrences identifies `localOperator` for the integrated action of the given function with its Bochner integral operator on $E$. Integrability of the tested orbit lets $j$ pass through that integral. Induction on the list passes $j$ through the entire product. Using $L'j=jL$ and $j^*j=1$ gives the compression identity.

Choose at each place a smooth rank-one endomorphism $e_v=\psi_v\otimes w_v$ with $\psi_v(w_v)=1$, using a nonzero vector in the irreducible model. Write $M(e)$ for their local product. Then $Z=M(e)P$ is nonzero by `localProd_comp_ne_zero`. The commuting action commutes with the projection by the fixed vector argument and with the local product by `localProd_commute_of_commute`. Each $e_v$ is realized by a Hecke test by admissibility and irreducibility. For this tuple, the compression of the trace-class ambient operator equals $M(e)LP=ZL$, since $L$ also commutes with the projection. The trace-class ideal property gives the conclusion.

The stronger helper `kpProjectedTestRestriction` first compresses the product without a level projection. Commuting $P$ through the integrated local tests and $L$ yields the same formula with $P$ applied on the left after compression. Trace class of these projected compressions suffices in the rank-one argument. The right-projection case follows using $P'j=jP$ and the ideal property.
