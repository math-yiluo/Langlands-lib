# Detecting weak exponents with one cell at a time

`WeakBlock.necessity` derives `WeakJacquetBounds` from analytic temperedness for every quotient Haar measure. The proof chooses one such measure by `glBlockCentralQuotientTopology`. `weak_iff` identifies the monotonicity of the absolute values in the statement with the block ratio inequalities.

Fix a generalized exponent $\chi$ for the normalized Jacquet representation and a weakly contracting tuple $a$. Write $g$ for the corresponding block scalar matrix and $d$ for its Levi modulus. In `eigen_test`, the difference between the normalized action of $a$ and $\chi(a)$ preserves the character space of a fixed order and is nilpotent there. The kernel argument of `Langlands.Representation.Exponents.JacquetEigenvectorProof` gives a nonzero eigenvector for this one element. Lift it to $x$ and take a compact open subgroup $K$ fixing $x$ with block Iwahori factorization. Choose a linear functional separating the Jacquet class of $x$ from zero. Precomposing with projection to the quotient and averaging over $K$ yields a smooth dual vector $\ell$ with $\ell(x)\ne 0$.

Every $a^m$ is weakly contracting. The compression identity `blockCompressedAction_mk` removes the average after projection. Undoing the normalization gives

$$
\ell(\rho(g^m)x)=\lambda^m\ell(x),\qquad \lambda=\sqrt d\,\chi(a).
$$

Both fixed-vector conditions make this coefficient constant on $Kg^mK$. Its norm descends to the central quotient. For $P=2+\varepsilon$, $\varepsilon>0$, `WeakBlock.volume` and the integral over the individual cell give

$$
(|\lambda|^P d^{-1})^m |\ell(x)|^P\mu(q(K))\leq \int_{G/Z(G)}|\ell(\rho(g)x)|^P\,d\mu.
$$

The right side is finite and the fixed factor on the left is positive. In `power_test` unboundedness of powers forces $|\lambda|^P d^{-1}\leq 1$. Continuity as $\varepsilon$ decreases to zero gives $|\chi(a)|^2\leq 1$. This argument permits overlapping cells, including tuples on chamber walls. It adapts the power estimate of `Langlands.Representation.Classification.ProductLeviTemperedExponentNecessityProof` and the cell calculation of `Langlands.Representation.Jacquet.IwahoriSquareIntegrableBound`.
