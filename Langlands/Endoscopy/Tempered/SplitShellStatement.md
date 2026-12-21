# Descent to the nilpotent cone in split classical groups

Let \(F\) be a nonarchimedean local field of characteristic zero,
\(G\) a split symplectic or split odd special orthogonal group, and
\(Y\) its Lie algebra in the `SplitBC` model. Use the continuous action
of \(G(F)\) by conjugation. Write \(N\) for the nilpotent cone in \(Y\).

`SplitShellStatement` concerns a sequence \(R_m\) of distributions on
the Schwartz–Bruhat space of \(Y\) and a nonzero scalar \(p\) with
\(p^h\to0\) as \(h\to\infty\). It assumes

* `LatticeInvariance` for \(R_m\). For each compact set of group
  elements and each compact open additive subgroup \(M\), the
  distributions are eventually invariant under these elements on
  all \(M\)-translation-invariant tests.
* `ConicVanishing` for \(p,N,R\). For each compact set \(C\) disjoint
  from \(N\) and each such \(M\), the distributions eventually vanish
  on all lattice coset tests for \(x+M\) with
  \(p^h(x+M)\subset C\) for some integer \(h\ge0\).

The conclusion `LocalHoweBounds` gives eventual vanishing on each
test that vanishes on \(N\). It also gives one compact open additive
subgroup \(L\) such that the restrictions of all sufficiently late
\(R_m\) to \(L\)-translation-invariant tests lie in a common
finite-dimensional subspace of the algebraic dual.

This is a derived step toward the local character expansion used in
AGIKMS, Appendix D.4, pp. 188–189. It isolates what is needed of the
distributions after the group-specific descent on the cone.
