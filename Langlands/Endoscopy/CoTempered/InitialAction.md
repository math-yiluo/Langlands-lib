# Reflected Jacquet operators and induction columns

`InitialActionStatement` derives the operator comparisons used in `InitialChosen.Routes` from table multiplicities. Its motivation is the Aubert duality step in AGIKMS, arXiv:2410.13504v3, Lemma 7.2.2(2), printed pp. 122–124.

Let $J$ be Jacquet data for a packet table with point universe $g$ and carrier universe $\max(g+1,r)$, and let $S$ be a Jacquet table on the same labels. Let $E$ have local field data $T$ and let $c$ be a field automorphism continuous in both directions. For each label $b$ write $\varphi_b$ for entrywise $c$ followed by inverse transpose in rank $J.\mathrm{rank}(b)$. `reflected` keeps every rank and parabolic choice of $J$ and pulls its matrix representations back by $\varphi_b$.

Suppose $U$ is a permutation of the irreducible table labels whose inverse sends $(H,\pi)$ to $(H,\delta_H\pi)$ for the given table duality. Require positive ranks, `SegAttached` for the chosen attachment predicate, and `Actual` for the original operators $S.\mathrm{jac}$. In particular each matrix factor is a real determinant twist of an attached irreducible unitarizable supercuspidal. Require `Entries` at each chosen Levi. This asks for the rational product and Weyl coordinates of `InitialRoute.Connected` with action $\varphi_b$, or, if either distinguished subgroup is proper, the two `InitialRoute.Compared` multiplicity comparisons for the specified twists. Missing Levis require no comparison.

Let $[U]$ act by permutation on finite sums with natural coefficients. Define $N_{b,d}=[U]^{-1} S.\mathrm{jac}_{b,d}[U]$. Then

* $N$ computes the actual Jacquet counts of `reflected`.
* For each $b,d$ there is an attached irreducible unitarizable supercuspidal $Y$ such that the original and reflected factors are twists of $Y$ and $\varphi_b^*Y$ by $(d-1)/2$ and $-(d-1)/2$, respectively, with subtraction in the reals.
* Each $b$ has a `JacquetRun` with this permutation and these operators. The comparison $[U]N_{b,d}=S.\mathrm{jac}_{b,d}[U]$ holds for every natural $d$, including exponent zero at $d=1$.
* Every operator $A$ computing `ActualInduction` for the original factor at $b,d$ satisfies $[U]A=A[U]$.
