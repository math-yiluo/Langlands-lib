# The inducing part of the weak Bruhat expansion

## Setting

Fix a standard parabolic family of the connected reductive group \(G\) over the number field \(F\), a subgroup \(K\subset G(\mathbb A)\) that is an Iwasawa compact for the minimal parabolic \(P_0\) (`IsIwasawaCompact`: \(K\) compact and \(G(\mathbb A)=P_0(\mathbb A)K\)), a matrix representation \(\rho\) of \(G\), and the smooth archimedean structure of \(G\) with its differential commutator. For a standard index \(Q\), \(K\) is also an Iwasawa compact for \(P_Q\) (`isIwasawaCompact_index`), and \(h_{Q}\) denotes that datum. The twist of a function \(u\) by a parameter \(\mu\in\mathfrak a_{Q,\mathbb C}^*\) is \(u_\mu(g)=u(g)\,m_Q(g)^{\mu}\), computed with the Iwasawa height for \(K\) (`IsIwasawaCompact.parameterTwist`).

A square-integrable twist decomposition of \(f\) along \(Q\) (`IsSquareIntegrableTwistDecomposition`, Delorme p. 15, between (3.7) and Remark 3.9) is a finite set \(s\) of parameters with square-integrable inducing forms \(v_\lambda\) for \(P_Q\) (`IsSquareIntegrableInducedForm` with \(K\), \(\rho\)) such that \(f-\sum_{\lambda\in s}(v_\lambda)_\lambda\) satisfies `IsSquareIntegrableOrthogonal`. That condition is Delorme's defining condition for \(\mathcal A^{\mathrm{temp},c}_Q(G)\) after (3.7): for every square-integrable inducing form \(\phi\) of \(P_Q\) and every point \(x\) of the positive split component of \(P_Q\), the integral \(\int_K\int_{M_Q(F)\backslash M_Q(\mathbb A)^1}\phi(xmk)\,\overline{r(xmk)}\,dm\,dk\) of the remainder \(r\) converges absolutely and vanishes.

## Statements

`WeakBruhatInducingSumStatement` fixes source and target standard indices, standard Bruhat data \(b\) between them (`StandardBruhatConstantTermData`), \(K\) as an Iwasawa compact for the source parabolic, and a root presentation \(r\) of the source parabolic (`ParabolicRootPresentation`) whose maximal split torus embedding `r.data.i` and whose map `CommGroupScheme.groupHom r.data.f` from the split component to that torus are monomorphisms on the underlying schemes (the two `Mono` instance arguments), whose relative Weyl group `relativeWeylGroup r.data.i` is finite (the `Fintype` instance argument), and whose split component and torus are split tori. It assumes

1. \(K\) is a maximal compact subgroup of \(G(\mathbb A)\) and \(\rho\) is a closed immersion;
2. \(\varphi\) is a square-integrable inducing form for the source parabolic;
3. for each full-source Bruhat index \(w\) (`FullSourceIndex`), \(\lambda\mapsto\mathrm{term}_w(\lambda)(g)\) is meromorphic in linear coordinates with domain of holomorphy \(D\supset i\mathfrak a^*\) (`IsMeromorphicInCoordinatesOn`);
4. there is \(R\) such that \(\mathrm{term}_w(\lambda)\) equals the Bruhat summand `StandardBruhatConstantTermData.summand` of \(w\), \(\varphi\), \(\lambda\) (with the minimal Iwasawa datum) for every \(R\)-regular \(\lambda\) and every \(w\).

It concludes that for every imaginary \(\lambda\) there are \(k\in\mathbb N\), square-integrable inducing forms \(u_1,\dots,u_k\) for the target parabolic and parameters \(\mu_1,\dots,\mu_k\) of the target with
\[
 \sum_{w}\mathrm{term}_w(\lambda)=\sum_{i=1}^k (u_i)_{\mu_i}+\sum_{w:\ \text{target index of }w\neq\text{target}}\mathrm{term}_w(\lambda).
\]

`MinimalWeakTermTwistSumStatement` assumes

1. `EisensteinWeakBruhatConstantTermStatement` (Delorme (4.3): continued full-source Bruhat terms whose sum is the unitary weak constant term of the continued Eisenstein series);
2. \(K\) is a maximal compact subgroup of \(G(\mathbb A)\), its preimage in every standard Levi \(M_J(\mathbb A)\) is maximal compact, and \(\rho\) is a closed immersion;
3. \(\varphi\) is a square-integrable inducing form for a standard parabolic \(P\), \(K\) is an Iwasawa compact for \(P\), \(r\) is a root presentation of \(P\) (`ParabolicRootPresentation`) whose maximal split torus embedding `r.data.i` and whose map `CommGroupScheme.groupHom r.data.f` from the split component to that torus are monomorphisms on the underlying schemes (the two `Mono` instance arguments), whose relative Weyl group `relativeWeylGroup r.data.i` is finite (the `Fintype` instance argument), and whose split component and torus are split tori, and \(E,D_E\) are a continuation of the Eisenstein series: \(D_E\supset i\mathfrak a_P^*\), each \(\lambda\mapsto E(\lambda)(g)\) is meromorphic in linear coordinates with domain of holomorphy \(D_E\), and \(E(\lambda)=E(\varphi,\lambda)\) for \(R\)-regular \(\lambda\), for some \(R\).

For every real parameter \(x\), every weak constant term \(\chi\) of \(E(ix)\) along the minimal parabolic (`IsWeakConstantTerm`) and every square-integrable twist decomposition \((s,v)\) of \(\chi\) along the minimal parabolic, it concludes
\[
 \chi=\sum_{\lambda\in s}(v_\lambda)_\lambda .
\]

## Proof

`weakBruhatInducingSum`: for each equal-Levi index \(w\) (a full-source index with target intersection equal to the target), `continuedEqualLeviBruhatSummand` (using `intertwiningSquareIntegrableExpansion`) gives a Levi projection \(\pi\), a Weyl conjugation \(c\), square-integrable inducing forms \(v_{w,j}\) for the target and coefficients \(a_{w,j}\). These satisfy \(\mathrm{term}_w(\lambda)=\sum_j a_{w,j}(\lambda)\,(v_{w,j})_{w\lambda}\) on the imaginary axis, with the Weyl-transported parameter \(w\lambda\) (`weylParameter`). Put \(u_{w,j}=a_{w,j}(\lambda)v_{w,j}\), which is again square-integrable because these forms make up a submodule (`squareIntegrableInducedForms`). Twisting is linear (`IsIwasawaCompact.parameterTwist_smul`). Reindexing the finite sigma type of pairs \((w,j)\) by `Fintype.equivFin` gives the first sum. The full sum over full-source indices splits into the indices whose target intersection is the target and the remaining ones (`Finset.sum_subtype`, `Finset.sum_filter`).

`minimalWeakTermTwistSum`: choose Bruhat data from \(P\) to the minimal parabolic (`nonempty_standardBruhatConstantTermData`). The weak Bruhat statement supplies the continued terms and identifies their sum at \(ix\) with a weak constant term of \(E(ix)\). The previous theorem writes that sum as a finite twist sum plus the terms with target intersection different from the minimal index. Every target intersection is contained in the minimal index (`targetIndex_le`), and the minimal index has no roots, so there are no such terms. Uniqueness of the weak constant term (`IsWeakConstantTerm.unique`) gives \(\chi=\sum_i(u_i)_{\mu_i}\). The remainder \(\chi-\sum_i(u_i)_{\mu_i}=0\) is orthogonal, so `IsSquareIntegrableTwistDecomposition.twistSum_eq` identifies the twist sum of the supplied decomposition with \(\sum_i(u_i)_{\mu_i}=\chi\).

## Source

The weak Bruhat input is Delorme's weak constant-term formula (4.1)–(4.3), journal pp. 16–17. At the minimal parabolic every full-source term has full target intersection, and the statement identifies the whole weak term with the square-integrable twist sum. This is the form in which (7.12), journal p. 25, applies the regularized pairing to the twists for \(Q=P_0\). [Delorme, *On the spectral theorem of Langlands*](https://doi.org/10.1016/j.aim.2023.109107)
