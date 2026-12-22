# Local Fourier bounds for split symplectic and odd orthogonal characters

`Langlands.Endoscopy.SplitBC.SplitHoweStatement` supplies the Fourier
extension bounds used by `LocalHoweStatement` in the split cases. This
is a derived step towards the character expansion used in AGIKMS,
Appendix D.4, pp. 188–189.

Let \(F\) be a nonarchimedean local field of characteristic zero. Take
the split symplectic or odd special orthogonal group \(G\) of rank
\(n\), its matrix Lie algebra \(Y\), and the adjoint action. Let \(e\)
be an open partial homeomorphism from \(Y\) to \(G\) with zero in its
source, given there by matrix exponential. Let
\(\beta(x,y)=c\,\mathrm{tr}(xy)\) for \(c\in F^\times\). The chart
intertwines conjugation wherever both arguments are in its source, and
\(\beta\) is invariant.

Use the module topology, Borel measures, a two-sided Haar measure
\(\mu\) on \(G\), additive Haar measure on \(Y\), and a unitary
additive character of \(F\). Write \(T\) for `pairingFourierSB` with
the given symmetry and nondegeneracy of \(\beta\). For an irreducible
admissible representation \(\pi\), let \(Q\) be any distribution on
\(Y\) such that
\[
  Q(T\phi)=\Theta_{\pi,\mu}(f)
\]
whenever `InChart e φ f` holds. For \(t_k\in F^\times\) tending to
zero put \(R_k=\mathrm{dilateDistribution}(t_k^2,Q)\).

Assume `LatticeInvariance G R`, eventual invariance at each fixed
compact open translation level, uniformly on compact sets of group
elements. Then `LocalHoweBounds` holds for the nilpotent cone of \(Y\).
Thus every test vanishing on that cone is eventually killed by \(R_k\),
and for some compact open additive subgroup the restrictions of the
\(R_k\) to tests invariant under its translations eventually lie in a
single finite-dimensional subspace of the dual.
