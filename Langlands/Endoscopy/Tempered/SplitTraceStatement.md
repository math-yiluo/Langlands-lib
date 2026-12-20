# Triangular trace form for the split symplectic and odd orthogonal groups

`Langlands.Endoscopy.SplitBC.SplitTraceStatement` gives the triangular
realization used to evaluate the Weil index in
[Atobe et al., arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
Appendix D.5, pp. 190–191. It uses the Appendix A.3 Gram matrices from
`Langlands.Endoscopy.Classical.SplitBC`.

Let $F$ be a field of characteristic zero. For either $\mathrm{Sp}_{2n}$
or $\mathrm{SO}_{2n+1}$ with Gram matrix $J$, `lieSpace` is the subspace
of matrices satisfying $X^tJ+JX=0$. The form `lieTrace` on this space is
$\beta(X,Y)=\operatorname{tr}(XY)$.

The conclusion `TraceCartan.Realizes` with `CartanLines.split n`
asserts symmetry and left nondegeneracy and gives a linear decomposition
into a toral block and two opposite subspaces. Each of the latter pairs
to zero both with itself and with the toral block. The toral block has
$n$ ground field coordinates and pairing $2\sum_i x_i y_i$. Thus the
coefficients on its half diagonal are all one. The statement holds also
in rank zero. It provides the algebraic hypothesis of `TraceCartanStatement`
for these Lie algebras.
