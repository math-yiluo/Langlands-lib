# The weighted defect on induced distributions

Let $R\subset M\subset G$ be the Levi inclusions of `InducedRows` over a nonarchimedean local field of characteristic zero. For comparison inputs $C$ at $M$ write $E_M^G$ for `weightedDefect C`, the endoscopic weighted integral minus the invariant one. The endoscopic integral is defined on the transfer image by descent of the individual weighted terms. The transfer image is the geometric space by `LeviTransfers.image`.

Fix a system `T` of induced rows. It gives normalized constant terms $c$ from $M$ to $R$ and $f_L$ from $G$ to each of a finite family of intermediate spaces $L$ containing $R$. Assume ordinary descent on geometric distributions, induction of allowed stable inputs compatible with transfer, and individual endoscopic descent with the same real descent coefficients and the indicated lower endoscopic integrals. The split components satisfy $\mathfrak a_G\subseteq\mathfrak a_M\subsetneq\mathfrak a_R$ and $\mathfrak a_G\subseteq\mathfrak a_L\subseteq\mathfrak a_R$. For $\mathfrak a_L\ne\mathfrak a_G$, the lower triplet precedes the ambient one and the lower inputs belong to the specified comparison domain.

`InducedDefectDescentStatement` asserts that for every geometric distribution $\gamma$ on $R$, $c^*\gamma$ is geometric on $M$ and
$$
 E_M^G(c^*\gamma)=\sum_L d_R^G(M,L)\,f_L^* E_R^L(\gamma).
$$
Under the local comparison induction hypotheses for this domain the left hand side is zero. The identity itself precedes the induction hypothesis. It is an equality of distributions in the chosen measure coordinates and includes singular geometric inputs.

The formula is the descent step in Arthur, *A stable trace formula III*, §3, p. 34, for induced arguments of the cuspidal error term. The individual, transferred and invariant formulations follow Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.14(i), pp. 233–234, II.1.15(1), p. 258 and II.1.7, p. 199. The statement isolates the deduction from `InducedRows`. It does not construct those data or assert existence of an error test function.
