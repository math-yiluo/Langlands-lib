# The connected fixed group of a stable Levi subgroup

`FixedLeviCentralizerStatement` is the following assertion, for a field
\(k\) in universe `u`. Let \(G\) be a connected reductive \(k\)-group and
\(\alpha\) an automorphism of \(G\) with \(\alpha^n=1\) for some \(n>0\)
invertible in \(k\). Let `p : P ⟶ G` be a parabolic subgroup
(`IsRelativeParabolicSubgroup`) and `l : L ⟶ P` a Levi subgroup of \(P\)
(`IsRelativeLeviSubgroup`). Suppose that \(\alpha\) preserves both: there are
automorphisms `αP` of \(P\) and `αL` of \(L\) with
`p ≫ α.asIso.hom = αP.hom ≫ p` and `l ≫ αP.hom = αL.asIso.hom ≫ l`. Let
`i : D ⟶ G` and `iL : DL ⟶ L` be neutral representatives of the fixed
subgroups of \(\alpha\) and of `αL` (`IsConnectedFixed` from
`Langlands.Endoscopy.Weighted.PrimeToFixed`). So \(D=(G^\alpha)^\circ\) and
\(D_L=(L^{\alpha_L})^\circ\). Let `f : DL ⟶ D` satisfy
`f ≫ i = iL ≫ l ≫ p`. Since `i` is a monomorphism, `f` is the inclusion
\(D_L\subseteq D\).

Conclusion: there is a split subtorus `a : A ⟶ D` (`IsSplitSubtorus`: \(A\)
is a split torus and `a` a closed immersion) whose centralizer subgroup
functor `torusCentralizer a` is represented by `f`. In words, \(D_L\) is the
centralizer in \(D\) of a split torus of \(D\).

The file states this and does not prove it.

## Source

Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343
(2009), §4.3, p. 142. There \(\eta\) is an element of finite order prime to
\(p\) of the twisted Levi set \(\tilde K_M\), \(\theta\) is the automorphism
of \(G\) it induces, and \(G_\eta\), \(M_\eta\) are the connected
centralizers. Waldspurger writes: "Le groupe \(M_\eta\) est un groupe de
Lévi de \(G_\eta\): c'est le commutant dans \(G_\eta\) du sous-tore de
\(T\) dont le groupe des cocaractères est
\(X_*(Z^0_M)^{\theta,\Gamma_F}\)." He then gives
\(x^*\in X_*(Z^0_M)^{\theta,\Gamma_F}\) whose non-negative weight spaces
in \(\mathfrak g\) form the Lie algebra of a \(\theta\)-stable parabolic
subgroup with Levi component \(M\). The weight spaces of the same
\(x^*\) in \(\mathfrak g_\eta\) give a parabolic subgroup of \(G_\eta\)
with Levi component \(M_\eta\).

The statement here abstracts that situation. The automorphism \(\alpha\)
plays the role of \(\mathrm{Ad}(\eta)\), and \(P\), \(L\) play the role of
the \(\theta\)-stable parabolic subgroup and its Levi component \(M\). It
asserts only the existence of some split torus with centralizer \(D_L\),
not the particular torus of the quotation.

## Why the hypotheses are there

The parabolic subgroup must be \(\alpha\)-stable. Stability of \(L\)
alone is not enough. Take \(G=\mathrm{GL}_2\) over a field of
characteristic different from \(2\), \(L\) the diagonal torus and
\(\alpha\) conjugation by the permutation matrix
\(w=\begin{pmatrix}0&1\\1&0\end{pmatrix}\), so \(n=2\). Then \(\alpha\)
preserves \(L\), and \(D_L\) is the centre of \(G\). The group \(D\) is the
centralizer of \(w\), a maximal torus of \(G\). It is commutative, so the
centralizer in \(D\) of any torus is all of \(D\), which has dimension
\(2\), while \(D_L\) has dimension \(1\). Here \(\alpha\) exchanges the two
Borel subgroups containing \(L\), so no \(\alpha\)-stable parabolic
subgroup has Levi subgroup \(L\).

The hypothesis that \(n\) is invertible in \(k\) makes the fixed groups
smooth. It is the situation of the source, where \(\eta\) has order prime
to \(p\) and \(F\) has characteristic zero.

## Expected proof

By Conrad, Gabber and Prasad, *Pseudo-reductive groups*, 2nd ed.,
Proposition 2.2.9, \(P=P_G(\lambda)\) for a cocharacter \(\lambda\) of
\(G\) defined over \(k\). By Borel, *Linear algebraic groups*, 2nd ed.,
Proposition 20.5, Levi \(k\)-subgroups of \(P\) are conjugate under the
rational points of its unipotent radical, so \(\lambda\) can be chosen with
\(L=Z_G(\lambda)\). Then \(\lambda\) takes values in the central torus
\(Z(L)^\circ\). Since \(\alpha\) preserves \(P\), \(L\) and hence the
opposite parabolic subgroup containing \(L\), each \(\alpha^j\circ\lambda\)
has the same signs on the weights of \(Z(L)^\circ\) in \(\mathfrak g\) as
\(\lambda\). So \(\lambda'=\sum_{j<n}\alpha^j\circ\lambda\) satisfies
\(P_G(\lambda')=P\) and \(Z_G(\lambda')=L\), and \(\lambda'\) is fixed by
\(\alpha\). Its image \(A\) is a split torus in \(G^\alpha\), connected,
hence in \(D\). Then \(Z_D(A)=D\cap L\). By Borel, Corollary 11.12, the
centralizer of a torus in a connected group is connected. Hence
\(Z_D(A)\) is a connected subgroup of \(L^\alpha\), so it lies in \(D_L\).
Conversely \(D_L\) centralizes \(A\) and lies in \(D\). If \(L=G\), then
\(\lambda'\) may be trivial and \(A\) is the trivial torus.
