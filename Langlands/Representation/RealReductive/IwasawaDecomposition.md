# The Iwasawa decomposition of a linear real reductive group

`Langlands.RealReductive.IwasawaDecompositionStatement` is a proposition about
every `RealReductiveGroup 𝔸 G`. Write \(\mathfrak g=R.\mathrm{lieAlgebra}\),
\(\mathfrak p=R.\mathrm{pSpace}\) for the \(-1\)-eigenspace of `R.lieCartan`,
and \(K=R.\mathrm{maximalCompact}\) for the Cartan fixed subgroup. For every
maximal abelian subspace \(\mathfrak a\subseteq\mathfrak p\) and every regular
\(H\in\mathfrak a\), let \(\mathfrak n\) be the sum of the restricted root
spaces with positive value on \(H\). The proposition states that

\[
\mathfrak a\times\mathfrak n\times K\longrightarrow G,\qquad
(X,Y,k)\longmapsto \exp(X)\exp(Y)k
\]

is a homeomorphism and a \(C^\infty\) diffeomorphism. The two existential
witnesses have the same forward map `R.iwasawaMap a H`, which applies `R.exp`
to \(X\) and \(Y\) through their inclusions in \(\mathfrak g\).
The domain has the product of the two vector subspace topologies and the
subgroup topology on \(K\). The diffeomorphism uses the real vector-space
charts on \(\mathfrak a\) and \(\mathfrak n\), together with
`R.compactChartedSpace` on \(K\) and `R.expChartedSpace` on \(G\). The charts
on \(K\) and \(G\) and the model-space norms from `moduleNormedRing 𝔸` are
the ones in `CartanDecompositionStatement`. [Cartan decomposition](CartanDecomposition.md)

## Maximal abelian subspaces and positive roots

The parameter `a` is a `LieSubalgebra ℝ R.lieAlgebra`.
`R.IsMaximalAbelianSubspace a` requires maximality among the abelian Lie
subalgebras contained in `R.pSpace`. Every abelian subspace is closed under
the Lie bracket, so the two notions of maximality agree.
`R.IsRestrictedRegular a H` expresses equality of the centralizers of \(H\)
and \(\mathfrak a\) in \(\mathfrak g\).

For \(X\in\mathfrak a\), the operator \(\operatorname{ad} X\) is self-adjoint
for the trace inner product \(\langle U,V\rangle=\operatorname{tr}(L_{U^\dagger V})\),
where \(L\) denotes left multiplication on \(\mathbb A\). This follows from
\(X^\dagger=X\) and cyclicity of trace. The operators commute by the Jacobi
identity and abelianness of \(\mathfrak a\), so they admit a joint eigenspace
decomposition on \(\mathfrak g\). For a real linear functional \(\alpha\) on
\(\mathfrak a\), the joint eigenspace \(\mathfrak g_\alpha\) is the space of
\(Y\) satisfying \([X,Y]=\alpha(X)Y\) for all \(X\in\mathfrak a\). The
restricted roots are the nonzero \(\alpha\) with \(\mathfrak g_\alpha\ne 0\).
The joint zero space is the centralizer of \(\mathfrak a\). The centralizer
of \(H\) is the sum of the joint eigenspaces with \(\alpha(H)=0\), so \(H\)
is regular exactly when it lies off every restricted root hyperplane.

The positive systems are the sign choices on the chambers of these
hyperplanes. Equivalently, if a positive system is presented by a base
\(\Delta\) of simple roots, prescribe \(\delta(H)=1\) for every
\(\delta\in\Delta\). The simple roots are linearly independent, so these
equations have a solution in \(\mathfrak a\), including when the roots
span a proper subspace of its dual. Each positive root is a nonzero
nonnegative combination of the simple roots, and the negative roots are
the opposites of the positive roots. Thus \(H\) is regular and gives the
prescribed signs.
With an empty root system the conditions on \(H\) are vacuous.

On each joint eigenspace, \(\operatorname{ad} H\) acts by \(\alpha(H)\).
Grouping the joint eigenspaces by this scalar identifies their positive
sum with `R.iwasawaNilpotentSpace H`, the supremum of the eigenspaces of
`LieAlgebra.ad ℝ R.lieAlgebra H` indexed by positive real scalars.

## Comparison with Wallach and weighted matrix decompositions

Wallach §2.1.6 constructs the restricted roots and their positive sum, and
§2.1.7 treats the linear group \(G_0\). Its lemma prints the product \(nak\)
on p. 45 and its proof uses \(ank\) on p. 46, the order in Theorem 2.1.8(2).
The factors can be put in either order by the smooth change of variables
\((a,n)\mapsto (a,ana^{-1})\), since \(A\) normalizes \(N\).
The Lean statement takes the linear case of Theorem 2.1.8(2), with
\(\mathfrak a\) and \(\mathfrak n\) as exponential coordinates on \(A\)
and \(N\). In the faithful left regular representation, the commuting
self-adjoint elements of \(\mathfrak a\) are simultaneously diagonal, and
the exponential on diagonal real matrices has the entrywise logarithm
as inverse on its image. In an orthonormal eigenbasis of \(H\) ordered by
decreasing eigenvalues, the positive \(\operatorname{ad}H\)-eigenspaces
are strictly upper triangular, where the matrix exponential and logarithm
are inverse polynomials. These are the subgroup coordinates used in the
linear argument of §2.1.7.

The weighted matrix modules establish the covering \(G=PK\) for a
weight-defined block parabolic \(P\), a compact subgroup \(K\), and
representations with Hermitian remainders and a represented integer-weight
diagonal sequence. The conjugated version allows an arbitrary change of
basis under adjoint stability of the original matrix image. To use this
covering for Iwasawa surjectivity, a comparison would identify the weighted
subgroup with \(MAN\), with \(M\subseteq K\) normalizing \(AN\), so that
\(PK=ANK\). The displayed Iwasawa map specifies unique exponential and
compact factors with smooth dependence on \(g\).
[Weighted parabolic coverage](../../Group/WeightedPolarIwasawa.md)
[Coverage after a change of basis](../../Group/ConjugatedWeightedPolarIwasawa.md)

## Source

N. R. Wallach, *Real Reductive Groups I*, Academic Press, 1988.
Registered source `wallach-1988-real-reductive-groups-i`,
SHA-256 `c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
§2.1.6, printed pp. 44–45, gives the restricted roots and the Lie algebra
decomposition. §2.1.7, printed pp. 45–46, gives the linear group
decomposition. Theorem 2.1.8(2), printed p. 46, states the \(ANK\) factor
order. These are PDF pp. 64–66.
