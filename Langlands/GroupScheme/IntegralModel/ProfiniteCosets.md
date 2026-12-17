# Integral cosets under a profinite action on coefficients

Let \(L/F\) be a field extension with a ring topology on \(L\). Let a
compact zero-dimensional topological group \(\Delta\) act by \(F\)-automorphisms
of \(L\), with continuous orbit map for each scalar. Let \(G/F\) be affine
and locally of finite type, and take an [integral model](../IntegralModel.md)
of \(G_L\) over a domain \(R\) with fraction field \(L\) and open image in
\(L\). Denote the subgroup of integral points by \(N\).

`ProfiniteCosetsStatement` asserts that for each \(x\in G(L)\) there is an
open normal subgroup \(H\) of \(\Delta\) such that
\(\delta(x)\in xN\) for all \(\delta\in H\). For each \(\delta\in\Delta\)
some positive iterate of \(\delta\) on \(x\) lies in \(xN\).
The model need not be invariant under \(\Delta\). If the action preserves
\(N\), the second assertion gives periodicity on the coset space.

This is an auxiliary result for the passage to local Picard quotients in
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2, pp. 143–144.
Over the completed maximal unramified extension a point can have an infinite
orbit even though its integral coset is periodic under Frobenius.
