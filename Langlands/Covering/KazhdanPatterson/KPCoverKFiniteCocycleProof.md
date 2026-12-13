# The cocycle on archimedean compact-finite sections

The goal is the [composition identity](KPCoverKFiniteCocycleStatement.md) for all
parameters on the specified common domain. Write \(S(\omega)\) for the compact-finite
subspace of \(\mathcal F_0(\omega)\). We use the functional equation three times and
recover a section from its Eisenstein series at generic parameters, following
Bernstein–Lapid, *On the meromorphic continuation of Eisenstein series*, §§8.5–8.6.
The extra step for the given continuations is to justify continuity with a varying input
at every point of the common domain.

## A finite-dimensional space for the varying input

`IsKPIntertwiningContinuation.mem_span_of_expansion` compares two continuations of the
same integral. Suppose one is \(M_1\), meromorphic at each group element with holomorphy
domain \(D_1\), and the other is
\[
 \nu\longmapsto\sum_i a_i(\nu)\psi_i
\]
with finitely many meromorphic coefficients on a common domain. On the intersection
of the domains they agree by `IsKPIntertwiningContinuation.eq`. For an empty sum we
use the whole parameter space as the domain of the zero function, since there is then
no coefficient to ensure the given domain is dense. At every \(\nu\in D_1\), the first
continuation is continuous for the product topology on functions on the cover. The span
\(V\) of the \(\psi_i\) is finite-dimensional and hence closed in that topology. Taking
the limit within the dense coefficient domain gives \(M_1(\nu)\in V\) even where some
coefficients have poles.

`WeilHilbertSymbol.continuousAt_kpCoverKFiniteComposition` applies this argument to the
expansion for \(w,f\) in `KPCoverIntertwiningMeromorphicContinuation`. Every \(\psi_i\)
belongs to \(S({}^w\omega)\), so the second continuation \(M_Q\) is available on all of
\(V\). Choose a basis and write \(j\) for the map from its complex coordinate space into
the space of functions. The coordinates on \(V\) and the evaluations of \(j\) are
continuous by finite dimensionality. For fixed \(g\),
[`kpContinuedIntertwiningEvaluation`](KPContinuedIntertwiningEvaluation.md) supplies a
family of continuous linear forms \(v\mapsto M_Q(jv,\mu)(g)\) for \(\mu\in D_Q\).
Their values on each fixed vector are continuous by holomorphy. The domain \(D_Q\) is
open and locally compact, so `Langlands.Analysis.continuous_jointEvaluation` gives
joint continuity. Compose with the pair consisting of \(w\nu\) and the coordinates of
\(M_1(\nu)\) on the open set \(D_1\cap w^{-1}D_Q\).

## The generic identity and its extension

`WeilHilbertSymbol.kpCoverKFiniteIntertwiningCocycle_of_inputs` uses the common-domain
Eisenstein and intertwining families for compact-finite sections and the continued
constant term. It adapts the [smooth reduction](KPCoverSmoothCocycleReduction.md)
with the continuity just proved. Put \(\mu=w\nu\), \(\mu_2=w'\mu\),
\(\omega_1={}^w\omega\) and \(\omega_2={} ^{w'}\omega_1={} ^{w'w}\omega\).
Choose Eisenstein families \(E_0,E_1,E_2\) for the three characters and intertwining
families \(N_0,N_1\) for \(w'w,w'\) on the first two spaces, respectively. Their values
on their domains are compact-finite sections. Choose also the intertwining families
for every permutation on \(S(\omega_2)\).

Intersect the given domains with the domains of these auxiliary families, pulling
back by the indicated Weyl actions. Require also that the real parts of the coordinates
of \(l_2+\mu_2\) are pairwise distinct, where \(l_2=w'wl\). The resulting set is dense
by openness and density of each domain, finiteness of the Weyl group, the Weyl
homeomorphisms and `kpExponentRegular_isOpen_dense`. The common domains allow the
same set to work for the moving section. The functional equations give
\[
 E_2(N_0(f,\nu),\mu_2)=E_0(f,\nu)=E_1(M_1(\nu),\mu)
   =E_2(N_1(M_1(\nu),\mu),\mu_2).
\]
Apply the two constant-term formulas and `kpWeylExpansion_one_eq_of_constantTerm` to
identify the identity-permutation terms. The continuation at that permutation acts as
the identity by the integral formula and uniqueness. Thus the two inputs to \(E_2\)
coincide. Uniqueness identifies them with \(M_2(\nu)\) and \(M_Q(M_1(\nu),\mu)\).
At each group element the two sides are continuous at the desired parameter by scalar
holomorphy and the composition lemma. Equality on the dense set therefore suffices.

`kpCoverKFiniteIntertwiningCocycle_of_sections` obtains the finite expansion from
`kpCoverEisensteinInstance_of_cover` applied to `coverEisensteinTheorem`. It uses the
first three clauses of `KPCoverKFiniteSectionsStatement` and the compact-finite
constant-term formula. The root-hyperplane bounds are unnecessary here.

Finally `kpCoverKFiniteIntertwiningCocycle` applies this reduction to
[`kpCoverKFiniteSections`](KPCoverKFiniteSectionsProof.md) and
[`kpCoverKFiniteConstantTerm`](KPCoverKFiniteConstantTermProof.md).
This proves the identity throughout the specified common domain for every pair
of Weyl elements.
