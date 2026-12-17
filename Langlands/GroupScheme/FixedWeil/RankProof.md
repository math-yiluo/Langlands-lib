# Split rank on a transitive fixed Weil fibre

`Langlands.GroupScheme.FixedWeil.rank` proves `RankStatement` from
[`FixedWeil.Rank`](Rank.md). Let \(p:B\to K\) be a branch with stabilizer
\(H\), and suppose its translates exhaust the branches. For the affine
group \(G/K\) representing the fixed Weil points, the formula is
\[
  \operatorname{splitRank}(G)=\operatorname{rank}_{\mathbb Z}Y,
  \qquad Y=N_H X\subseteq X,\qquad N_H x=\sum_{h\in H}\tau(h)x .
\]
The toric rank calculation in Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Publ. Math. IHÉS **111** (2010), p. 49, Proposition 3.8.2 and
the paragraph after Corollary 3.8.3, motivates the formula. The proof
here uses the point functor directly.

By `baseIso` we can work over \(K\) with the finite algebra
\(C=K\otimes_R B\). Write \(\rho\) for the induced action on \(C\) and
again write \(p\) for the map \(a\otimes z\mapsto a\,p(z)\).
The branches \(q:C\to K\) have the right action \(q\cdot w=q\circ\rho(w)\).
Restriction along \(z\mapsto 1\otimes z\) and evaluation on pure tensors
show that this action is still transitive and that \(p\) still has
stabilizer \(H\).

## A closed split subtorus

The branches form a finite set \(Q\). For each \(q\) the characteristic
function of \(q\) lies in the image of evaluation \(C\to K^Q\).
Indeed, for each \(r\ne q\) choose \(z_r\) on which \(q\) and \(r\)
differ and take the product of
\((z_r-r(z_r))/(q(z_r)-r(z_r))\). By
`StabilizerImageDichotomy.isNilpotent_of_forall_algHom`, every element
of the kernel is nilpotent. Thus `branchIdempotents` lifts the
characteristic functions to complete orthogonal idempotents \(e_q\)
of \(C\). Uniqueness of idempotents with prescribed residues gives
\(\rho(w)e_{q\cdot w}=e_q\).

Write \(N:X\twoheadrightarrow Y\) for the norm with codomain its image.
For \(q=p\cdot g\) put \(L_q=N\circ\tau(g)\). If \(p\cdot g=p\cdot f\)
then \(gf^{-1}\in H\), so invariance of \(N\) under \(H\) makes this
independent of the choice of \(g\). In particular \(L_p=N\) and
\(L_q\circ\tau(w)=L_{q\cdot w}\).

For every \(K\)-algebra \(A\), `insert` sends a character
\(\chi:Y\to A^\times\) to the character
\[
  x\longmapsto \sum_{q\in Q} e_q\otimes\chi(L_q x)
  \quad\text{in }(C\otimes_K A)^\times .
\]
Orthogonality and completeness make insertion of these constants a
unital ring map on tuples, hence a group map on units. The two transport
identities give equivariance. This construction is natural in \(A\),
and evaluation at \(p\) recovers \(\chi\circ N\).

As a submodule of a finite free integral lattice, \(Y\) is finite free.
Choose a linear section \(s:Y\to X\) of \(N\) by projectivity. Evaluation
at \(p\) followed by precomposition with \(s\) retracts `insert` on
every test algebra. In `closed_of_retract`, `AffinePointComparison.map`
realizes these maps as group scheme morphisms \(D(Y)\to G\to D(Y)\)
whose composite is the identity. The second morphism is separated
since \(G\) is affine over \(K\), so `IsClosedImmersion.of_comp` shows
that the first is a closed immersion. A basis of \(Y\) identifies
\(D(Y)\) with a split torus, giving the lower bound.

## Bounding every closed split subtorus

Set \(d=|H|\). Choose \(n=dm+1>1\) nonzero in \(K\) with \(m=1\) or
\(2\). This is possible since \(2(d+1)-(2d+1)=1\). The count works
for composite \(n\) as well.

Suppose a point of \(G(K)\) killed by \(n\) evaluates trivially at \(p\).
Equivariance and transitivity make its evaluation trivial at every
branch. Under \(C\otimes_K K\simeq C\), each character value \(z\)
therefore has all residues equal to \(1\) and satisfies \(z^n=1\).
The geometric sum \(1+z+\cdots+z^{n-1}\) differs from \(n\) by a
nilpotent, so it is a unit. It annihilates \(z-1\), proving \(z=1\).
This is the key step of `detected` for a possibly nonreduced fibre.

In fact `norm_detected` only needs triviality on \(Y\) of the character
\(f:X\to K^\times\) obtained by evaluation at \(p\). Stabilizer
invariance gives \(f(N_H x)=f(x)^d\), so this triviality implies
\(f(x)^d=1\). Together with \(f(x)^{dm+1}=1\) it gives \(f(x)=1\).

Any closed split subtorus indexed by a finite set \(I\) injects on
\(K\)-points. Composing with evaluation and restriction to \(Y\),
and using a basis of \(Y\) indexed by \(J\), now gives an injection
\(\mu_n(K)^I\hookrightarrow\mu_n(K)^J\). Algebraic closure and the
choice of \(n\) give \(|\mu_n(K)|=n\). Thus \(n^{|I|}\le n^{|J|}\)
and \(|I|\le |J|\). Taking the supremum in `splitRank` proves the
upper bound.
