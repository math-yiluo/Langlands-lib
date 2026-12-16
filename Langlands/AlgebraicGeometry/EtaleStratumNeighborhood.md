# Small étale neighborhoods of strata

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §5.5.2, printed
pp. 98–99, groups the strata by their inertia and monodromy pair and
defines small étale opens of each type. This formulation isolates the
order argument, allowing any monotone labelling of a finite frontier
stratification.

Let \(S\) be a `FrontierStratification` on the underlying space of a
scheme \(X\). Let \(F\) be an order-preserving map from the stratum
indices to a partially ordered set \(I\). Write \(f\) for the resulting
label on points. For \(U\) étale over \(X\), `SmallOfType f U i` means
that the fibre of label \(i\) on \(U\) is nonempty and closed and that no
other label has both properties. This definition allows distinct strata
with the same label.

`EtaleStratumNeighborhoodStatement` asks for the following conclusions.

* Every point of every étale object lies in an open subobject small
  of the type given by that point. These objects therefore cover in
  the étale topology.
* The type of a small object is the least label occurring on it.
  Along every arrow \(V\to U\) between small objects the type of \(U\)
  is at most the type of \(V\).
* For any monotone family \(N_i\) of subgroups of an abelian group
  \(M\), each condition \(m\in N_{f(x)}\) holds on an open locus.
  On a small object of type \(i\), the intersection of the relations
  over its points is exactly \(N_i\).

The key topological observation is that inverse images of lower sets
are finite unions of stratum closures, hence closed. At a point of
type \(i\), one can remove the closures of all label fibres whose
closures miss the point. The remaining labels are at least \(i\), and
every remaining fibre has the point in its closure. Conversely, on
any étale object each minimal occurring label has closed fibre.

Thus the presheaf in `EtaleRelationQuotient` has value \(M/N_i\)
on such a small object, with restriction induced by the identity of
\(M\). This describes the input to sheafification. A disconnected
small object may admit independent locally constant representatives on
different components in the associated sheaf.
