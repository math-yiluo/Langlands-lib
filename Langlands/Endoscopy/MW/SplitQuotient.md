# The determinant on the real Levi quotient

`Langlands.Endoscopy.MW.SplitQuotientStatement` gives the determinant
in Mœglin and Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, I.3.3 (2), p. 61, for the split spaces attached to a
standard Levi in a based root datum.

Let the finite group \(\Gamma\) preserve the base \(\Delta\) and the
Levi subset \(J\). In `Weighted.realFrame`, a real cocharacter is a
rational linear form on the rationalized character lattice with values
in \(\mathbb R\). `StandardLevi.realSpace` is \(\mathcal A_M\), the
\(\Gamma\)-fixed subspace annihilating \(J\). The analogous condition on
all of \(\Delta\) gives the subspace \(\mathcal A_G\) inside it. Evaluation
at representatives of the orbits \(\Omega=\Gamma\backslash(\Delta\setminus J)\)
is onto \(\mathbb R^\Omega\) with kernel \(\mathcal A_G\).

The commuting finite-order twist acts on cocharacters by precomposition
with the inverse action on characters. It acts on the evaluation tuple
by pullback along \(\sigma^{-1}\), where \(\sigma\) is its permutation of
\(\Omega\). The twisted split component \(\mathcal A_{\widetilde M}\) is
the kernel of \(1-\theta\) on \(\mathcal A_M\). The statement constructs
the induced operator \(D\) of \(1-\theta\) on
\[
  \mathcal A_M/(\mathcal A_{\widetilde M}+\mathcal A_G)
\]
and a linear equivalence intertwining it with the real extension of
\(d|_{dX}\) for \(X=\mathbb Z^{(\Omega)}\) and
\(d(e_o)=e_o-e_{\sigma^{-1}o}\). Consequently the natural central
comparison of `CenterQuotient` is surjective with finite kernel of
order \(|\det D|\). The split spaces here are defined in the root datum.
