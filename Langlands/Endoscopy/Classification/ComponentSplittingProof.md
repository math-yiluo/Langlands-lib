# Simultaneous splitting by changing one inclusion at a time

`componentSplitting` proves [ComponentSplittingStatement](ComponentSplitting.md). Fix an initial splitting with inclusions $i_j$ and projections $p_j$. For one index $j$, `part` forms the intertwiner
$$
 F_\chi=\sum_{a\in A}\chi(-a)T_a i_j .
$$
Translation of the summation variable and the action law $T_{a+b}=T_aT_b$ give $T_b F_\chi=\chi(b)F_\chi$ (`part_eigen`). Summing over all characters $\chi$ of $A$, the orthogonality relation $\sum_\chi\chi(-a)=|A|$ for $a=0$ and $0$ otherwise (`AddChar.sum_apply_eq_ite`) keeps only the term $a=0$. With $T_0=1$ this gives $\sum_\chi F_\chi=|A|\,i_j$ (`part_total`).

`rightInverse` applies $p_j$ and evaluates on a nonzero vector $z$ of the irreducible model; such a vector exists because a simple module is nontrivial. Since $p_ji_j=1$ and $|A|\neq0$ in $\mathbb C$, the identity above shows $p_jF_\chi z\neq0$ for some $\chi$. The admissible Schur lemma `admissibleSchur_scalarEndomorphism` of the [Schur module](../../Representation/Smooth/Schur/Proof.md) makes the endomorphism $p_jF_\chi$ of $\tau_j$ a scalar $c$, and $c\neq0$. The new inclusion $f=c^{-1}F_\chi$ satisfies $p_jf=1$, and $A$ acts on it by $\chi$.

`replace` uses $D=(f-i_j)p_j$. The identity $p_jD=0$ gives $D^2=0$, so $1+D$ and $1-D$ are inverse intertwiners of $\rho$. Postcompose all inclusions with $1+D$ and precompose all projections with $1-D$. The inverse identities preserve the retraction, orthogonality and total sum equations. The inclusion at $j$ becomes $i_j+(f-i_j)=f$. For $k\neq j$ orthogonality gives $p_ji_k=0$, so $Di_k=0$ and the inclusion at $k$ is unchanged.

`partialSplitting` treats any finite set of indices by induction, applying `rightInverse` and `replace` to the splitting already obtained. The eigencharacter equations established for earlier indices persist, since their inclusions are unchanged. The finiteness of $A$ supplies the `Fintype` instance used in the Fourier sums. Taking the full index set and choosing a character for each index finishes the proof, also when the index set is empty.
