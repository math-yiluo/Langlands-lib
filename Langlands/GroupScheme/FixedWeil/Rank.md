# Toric rank of a fixed Weil restriction

`Langlands.GroupScheme.FixedWeil.RankStatement` states a geometric fibre
calculation suggested by the paragraph following Corollary 3.8.3 of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, p. 49.

Let \(B\) be a finite algebra over a commutative ring \(R\) and \(K\) an
algebraically closed field over \(R\). A finite group \(W\) acts on \(B\)
and on a finite free integral lattice \(X\). Suppose the maps \(B\to K\)
over \(R\) form a single orbit, and choose one, \(p\), with stabilizer \(H\).
For an affine group scheme \(G/K\) whose affine points are naturally the
equivariant homomorphisms \(X\to(B\otimes_R A)^\times\) on \(K\)-algebras
\(A\), the assertion is

\[
  \operatorname{splitRank}(G)=\operatorname{rank}_{\mathbb Z} N_H X,
  \qquad N_H x=\sum_{h\in H}hx .
\]

Here `splitRank` uses closed split subtori. The formula accommodates
nilpotents in the fibre. Its lower bound comes from the canonical
decomposition of the finite \(K\)-algebra into local factors indexed by
the translates of \(p\). On the factor at \(p\), pull a character of
\(N_H X\) back by the norm and use constant units. Equivariance determines
the constants on every other factor. Evaluation at \(p\) and a section
of the surjective lattice map \(X\to N_H X\) give a retraction.

For the upper bound one can count torsion at a prime \(\ell\) invertible
in \(K\) and prime to \(|H|\). Such torsion in the units is determined
by its reductions to the residue fields. Equivariance therefore makes
evaluation at \(p\) injective on \(G(K)[\ell]\). The resulting invariant
characters into \(\mu_\ell(K)\) are determined by their restrictions to
\(N_H X\) since \(f(N_H x)=f(x)^{|H|}\). A split subtorus of rank \(n\)
has \(\ell^n\) such points. These arguments motivate the statement.
This module does not supply its proof.
