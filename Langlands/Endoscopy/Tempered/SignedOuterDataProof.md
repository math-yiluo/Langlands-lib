# From the exceptional equation to the outer packet data

The module proves `SignedOuterDataStatement` as `signedOuterData`. It combines the Whittaker count `inducedWhittaker` (the proof of `InducedWhittakerStatement`) with the exceptional normalization `signedOuterNormalization` (the proof of `SignedOuterNormalizationStatement`). The one new ingredient is the extraction of inducing genericity, `InducedWhittaker.Branch.generic_iff`.

## Genericity of the inducing representation

`InducedWhittaker.Branch.generic_iff` states that, under `InducedWhittaker.Branch`, the induction $\operatorname{ind}(c)$ of a support class $c$ has a nonzero $(U,\chi)$-functional if and only if its inducing representation has a nonzero functional for the product datum $(A\times B,\alpha\boxtimes\beta)$. The proof represents the class by a residual occurrence $b$, so that the induction and the inducing representation are those of $b$, and treats the two branches.

- If the parabolic meets the other component, the full cells are given. `InducedWhittaker.heredity` gives a linear equivalence between the $(U,\chi)$-functionals of the normalized induction on the full group and the functionals of the inducing representation for the product datum, and a linear equivalence preserves nontriviality.
- If the parabolic lies in the identity subgroup $H$, the private lemma `pieceGeneric` uses `twoPieceInduction`: the full induction is the sum of the zero extension of the induction to $H$ and its translate by the involution $\varepsilon$ outside $H$. Since $\varepsilon$ preserves $(U,\chi)$, `GenericIntertwining.Component.generic_iff` shows that the full induction is generic if and only if the $(U,\chi)$-component space of the induction to $H$ is nonzero. The subgroup $H$ is open, hence locally compact, and `InducedWhittaker.heredity` applied to the connected cells identifies that component space with the functionals of the inducing representation.

## The outer data

In `signedOuterData`, `inducedWhittaker` applied to the Whittaker line of the general linear factor, the residual multiplicity bound and the branch hypothesis gives two facts. Each induction has finite dimensional Whittaker space of dimension at most two when the parabolic lies in $H$ and at most one otherwise, and the dimensions summed over residual occurrences equal two. The first is the dimension hypothesis of `SignedOuterNormalizationStatement` and the second is the last component of `TablePlace.OuterData`.

`signedOuterNormalization` is applied with the Levi datum $(A\times B,\alpha\boxtimes\beta)$, the residual datum $(B,\beta)$ and the remaining hypotheses passed unchanged. Its three remaining premises are discharged as follows.

1. A general linear element $n$ of the block datum of coordinate $j$ is given by hypothesis as an element $a\in A$ on the $j$-th axis with $\alpha(a)=\psi_j(n)$. The pair $(a,1)\in A\times B$ lies on the corresponding axis of the Levi, and $(\alpha\boxtimes\beta)(a,1)=\alpha(a)\beta(1)=\psi_j(n)$.
2. A residual element $h\in B$ gives $(1,h)\in A\times B$ with $(\alpha\boxtimes\beta)(1,h)=\alpha(1)\beta(h)=\beta(h)$.
3. On a class whose induction is generic, `InducedWhittaker.Branch.generic_iff` gives a nonzero inducing functional $\omega$ for the product datum. The hypothesis on nonzero inducing functionals then provides the generic realization, the lift with the prescribed residual shift and `OuterEquationData` for $\omega$, which is what `SignedOuterNormalizationStatement` asks for.

The normalization yields $\ell(S\,\rho(\delta)\,y)=\ell(y)$ for every class, every $(U,\chi)$-functional $\ell$ of its induction $\rho$ and every vector $y$, where $S$ is the table self-map. Together with the even orthogonal type, the component outside the plus subgroup, the splitting, the involution $\delta\notin H$ with $\delta^2=1$, the detection hypothesis and the ambient multiplicity bound, all taken from the premises, this is `TablePlace.OuterData` for the involution $\delta$ and the datum $(U,\chi)$.
