# Holomorphic families in the Casselman–Wallach theorem

The statements use the fixed smooth compact picture of normalized
induction from a parabolic pair \(P=MAN\). They assume that the real reductive
group \(G\) is of inner type (`R.IsInnerType`). The acting group is a
finite central cover \(p\colon \widetilde G\to G\), with the identity
cover giving the linear case.
The inducing representation \(\sigma\) of \(\widetilde M\) is jointly
continuous and irreducible on a complex Hilbert space, preserves the norm,
and is admissible for \(\widetilde M\cap\widetilde K\).

`HolomorphicFamilyLiftingStatement` states the family lifting of
Theorem 11.7. Its Banach representation is jointly continuous. The
projection locally identifies the smooth charts on \(\widetilde G\) with
the exponential charts on \(G\). A compact-finite intertwiner commutes
with left translation by \(\widetilde K\) and with derivatives along the
lifted curves \(t\mapsto\widetilde{\exp}(tX)\) for every real Lie algebra
direction \(X\). The latter condition compares the derivative of an actual
normalized section, evaluated on \(\widetilde K\), with the derivative
of the image's Banach orbit. The extension consists of continuous linear
maps that agree with the given maps on compact-finite vectors and
intertwine translation by \(\widetilde G\) of the normalized sections.
Both families are holomorphic on the given open set after evaluation at
each vector and testing against any continuous complex linear functional
on the target. Evaluation of the extension is jointly continuous in
parameter and vector. The local formula in the proof of Theorem 11.7
gives this continuity through the Schwartz action.

`HolomorphicSchwartzPreimagesStatement` states the preimages of
Theorem 11.6. For each compact parameter set \(Q\), it chooses a
compact-finite generator \(\xi_Q\) as in Theorem 11.5. On an open
neighborhood of \(Q\), it gives a jointly continuous, pointwise
holomorphic family of continuous linear maps from the smooth compact
carrier to the Schwartz space. The open neighborhood formulation is
the holomorphy used in the construction of Appendix A. At each parameter
there is a normalized section representing \(\xi_Q\). For the image
\(f\) of \(v\) under the preimage map, the Bochner integral of
\(g\mapsto f(g)\xi_{Q,\nu}(g^{-1}k)\) exists and equals \(v(k)\) at
every \(k\in\widetilde K\). The choice of \(\xi_Q\) follows the choice of
\(Q\).

The linear case comes from Joseph Bernstein and Bernhard Krötz,
*Smooth Fréchet globalizations of Harish-Chandra modules*,
Israel J. Math. 199 (2014), 45–111. See Theorems 11.5–11.7 and the
proof of 11.7 on pp. 48–50, and Appendix A, §12.1.5, of
[arXiv:0812.1684v3](https://arxiv.org/abs/0812.1684v3). The finite
central cover versions extend the scope of the statements in the
source.
