# Root forms in the rationally conjugated Borel coordinates

`KPCoverBorelRootComparisonStatement` takes a parabolic presentation and the
parabolic and Levi isomorphisms from rational Borel conjugacy. For each pair
\(i<j\) in the standard Borel, it gives an actual root \(\beta\) in the
unipotent radical of the given presentation. With the diagonal exponents
\(\nu\) transported back along the inverse parabolic isomorphism, the
presentation's root functional at \(\beta\) is \(d(\nu_i-\nu_j)\) for some
\(d>0\) independent of \(\nu\).

The proof transports the given presentation by the ambient inner
automorphism. The parabolic and Levi isomorphisms identify the ranges of the
two parabolics and of the two Levis on every test scheme.
`kpBorel_mem_unipotentRoots_iff` supplies the positive Borel root for the pair
\(i<j\). `rootPresentationRootFunctionalComparison` carries it to a root of
the transported presentation and compares the two functionals by a positive
factor. Both the radical roots and their functionals are invariant under
transport by the ambient isomorphism. `kpBorel_rootFunctional` evaluates the
standard form as the diagonal difference times half the squared ambient
root length. Dividing this positive length factor by the comparison factor
gives \(d\).
