# Fixed scalar descent by integral trace averaging

`Langlands.Ngo.Counting.completedFixed` proves `CompletedFixedStatement`, the local field input for the comparison of Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, printed pp. 143–145.

Transport the completion embedding through `fixedFieldEquiv`. Its value on each scalar determines it uniquely, and `completedFieldAut_coe` gives equivariance. The image of the base field is closed since the field is complete and the embedding preserves distance. Frobenius fixes this image by $F$-linearity.

Let $x$ in the completion be fixed by Frobenius. Approximate it arbitrarily closely by $y$ in the inertia fixed field, and take a finite Galois extension $E/F$ inside that field containing $y$. Restriction to $E$ has open fibres. Density of powers modulo inertia and triviality of inertia on $E$ show that each conjugate $g(y)$ is obtained by a nonnegative power of the lift. As completed Frobenius is an isometry, all these conjugates are at the same distance from $x$.

Apply `Langlands.GroupScheme.LocalUnramified.exists_trace_eq_one_of_sq_mem` with the full ring of integers to get an integral $\theta$ of trace one. Its conjugates have absolute value at most one. Inside the completion,
$$
\operatorname{Tr}_{E/F}(\theta y)-x=\sum_{g\in\operatorname{Gal}(E/F)}g(\theta)(g(y)-x).
$$
The ultrametric inequality bounds the error by $|y-x|$. Thus the base field contains arbitrarily close approximants, proving descent by closedness. The integral weights avoid any division by the extension degree.
