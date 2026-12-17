# The two cocharacter quotient sheaves

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§5.5.2–4,
printed pp. 98–99, describes two quotients \(\Pi'\) and \(\Pi\)
of the constant cocharacter sheaf. The construction here takes as
input the data in that description.

Let a finite group \(G\) act on a finite free integral lattice \(M\)
via \(\rho\). A monotone labelling of the indices of a finite frontier
stratification of \(X\) by pairs of subgroups gives a function \(p\)
on the points of \(X\). Write \(p(x)=(I,W)\). The intended labels are
the inertia and monodromy groups. For every character \(\kappa\) of
\(M\) over an algebraically closed field of characteristic zero, specify
a subgroup \(W_0(\kappa)\) of \(G\). In the application this is the Weyl
group of the connected centralizer in the dual group.

* `neutralComponentSheaf` uses the kernel of the projection to the
  coinvariants \(M_W\).
* `componentSheaf` uses the common kernel of the \(W\)-fixed
  characters \(\kappa\) satisfying \(I\subseteq W_0(\kappa)\).

Both definitions use `EtaleRelationQuotient.sheaf` on the small étale
site of \(X\). Thus sections are locally represented by elements of
the lattice. `ComponentQuotientOnStrata` specifies the following
properties for a family of relations \(N\) indexed by the pairs.

1. Each relation holds on an open locus. The projection from the
   constant sheaf is an epimorphism. At every geometric point the
   map on germs of constant representatives is surjective with
   kernel \(N(p(x))\).
2. The relations common to a small étale object of type \(P\) are
   exactly \(N(P)\). This gives the presheaf values and the
   transitions induced by the identity on \(M\) before sheafification.
3. Along any map whose image has constant label \(P\), the inverse
   image is the constant sheaf of \(M/N(P)\), compatibly with the
   cocharacter projection.
4. At each geometric point with \(M^W=0\) the stalk is finite.

`ComponentSheavesStatement` asserts these properties for both sheaves
and the existence of a unique epimorphism from the first to the second
respecting the projections. The finiteness condition uses the integral
invariants from §5.4.7. Identification with the connected components of
the two Picard stacks additionally requires the geometric cocharacter
maps of §§4.10.3 and 5.5.1 and their kernel descriptions.
