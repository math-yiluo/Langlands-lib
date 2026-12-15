# The degree used in local classification

In `Langlands.Endoscopy.Classification`, `Index Q` records a quasi-split family, its size and any extension label. The source is Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`. See §§1.1–1.2 pp. 16–17 for the groups and parabolics, §1.5 pp. 19–20 for the parameters, §1.10 p. 29 for the swap and block decomposition, and Hypothesis 1.10.4 pp. 32–33 for the strict inequality.

## Parameters at a finite place

Write $W=W_F$ for a nonarchimedean local field of characteristic zero. The definitions work formally for any group with a topology. `Quadratic W` consists of continuous nontrivial characters with square one. Use these labels for quadratic extensions, with $W_E=\ker q$ for the associated character $q$. In the even orthogonal row `none` means the trivial character. `discriminant` inflates the character from $W_F$ to the whole parameter domain.

| Index | Group | `degree` | `Index.Fits` |
|---|---|---:|---|
| `oddSO n` | $\mathrm{SO}_{2n+1}$ | $2n$ | `ForOddSO`, alternating, determinant one |
| `sp n` | $\mathrm{Sp}_{2n}$ | $2n+1$ | `ForSp`, symmetric, determinant one |
| `evenO n η h` | $\mathrm O_{2n}^\eta$ | $2n$ | `ForEvenO`, symmetric, determinant $\eta$ |
| `unitary q n` | $\mathrm U_n$ | $n$ | `ForUnitary`, conjugate parity $(-1)^{n-1}$ for $n>0$ |

The degree is that of the dual standard representation for the identity component. The even group here is the **full** group. Its parameters use GL equivalence, so the one or two connected special orthogonal classes over such a parameter are not separate indices. GL factors enter as blocks. The unitary row uses a quadratic field as in §1.2. Split unitary places in a global comparison need a separate GL interpretation.

`Index.Param` selects the [bounded A-classes](../Parameter/LocalGL.md) at exactly this degree having a representative satisfying the [family test](../Parameter/ConjugateDuality.md). For `quadraticAction` take a witness $w$ of $q(w)\ne1$. Its square lies in the kernel. The conjugation is by $w^{-1}$ and the square in the pairing formula is $w^2$. The action fixes the Deligne and Arthur factors. `Tempered` requires trivial Arthur action on a representative. `CoTempered` means the class is `swapClass` of a tempered parameter of this group. The definitions do not prove independence of the chosen lift, identify Weil subgroups by class field theory or prove a comparison with L-homomorphisms.

## Proper Levi data and boundaries

`Index.ProperLevi G` records the sizes $[k_1,\ldots,k_t]$ for $\mathrm{GL}_{k_t}(E)\times\cdots\times\mathrm{GL}_{k_1}(E)\times G_0$. It requires $t>0$, each $k_i>0$, and a residual index $G_0$ in the same family with the same discriminant or extension. Each GL block and its conjugate dual occur in the image parameter. Thus the required balance is

$$N(G)=N(G_0)+2\sum_i k_i.$$

We extend the formulas to trivial residual groups. $\mathrm{SO}_1$, split $\mathrm O_0$ and $\mathrm U_0$ have degree zero, whereas $\mathrm{Sp}_0$ has degree one. At dimension zero both form symmetries are vacuous, so `ForUnitary` with natural subtraction at zero gives a harmless positive sign. The proof `h` excludes a nonsplit zero-dimensional orthogonal space. For the split even group we record a last torus $\mathrm{SO}_2\simeq\mathrm{GL}_1$ with its outer component as $\mathrm O_2$, as dictated by adjoining $T$ to a stable parabolic in §1.2. Indeed, choosing one of the two isotropic lines in the last split plane imposes no further condition on the connected torus. Thus the convention excludes $k_1=1$ with residual $\mathrm O_0$. These are numerical data only. Identifying the data of actual parabolics and constructing the embeddings are separate problems.

`StandardDescentStatement Q` asks for well-foundedness of `Index.Smaller` and strict descent for the residual degree and each $k_i$. The order pulls back the natural number order by `degree`. The sum in the balance is positive and bounds each block. The target is stated here without proof.

The Lean examples check that $\mathrm{SO}_5$ and split $\mathrm O_4$ are distinct at degree four, and $\mathrm U_3$ and $\mathrm{Sp}_2$ have degree three. They also check the boundary degrees and the tests at nonsplit $\mathrm O_4$ and $\mathrm U_3$. In Example 4.4.7 p. 92 the split $\mathrm O_4$ Borel has Levi $\mathrm{GL}_1\times\mathrm O_2$. `splitFourLevi` has list $[1]$ and balance $4=2+2$. Applying the descent target as a hypothesis gives `Smaller (splitEven 1) (splitEven 2)`.
