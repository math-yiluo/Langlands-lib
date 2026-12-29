# Orthogonality on a rational fibre

Arthur, *A stable trace formula II. Global descent formulas*, §6, pp. 79–81, passes from (6.6) to a sum over rational classes and cancels (6.8) for parameters outside the image. This module gives the character calculation on the actual rational fibre, conditional on the arithmetic data in `ParameterPairing`. For the application to transfer it takes the transformation law from Lemma 5.1 in the form used on p. 81 as a separate hypothesis.

Let $x$ be a rational section in the connected reductive group $G$ over a number field, and $i:I\to G$ represent its full centralizer, assumed connected reductive. As for `pairing`, take the separated and quasi-compact hypotheses on $G$, the smoothness and geometric connectedness hypotheses on $I$, and the simply connected derived group and torus-target duality data `HasseData`. Write $R$ for `AdelicallyConjugateClasses` at $x$ and $C$ for the cokernel on the localization kernels of the two dual centres. By finiteness of the centralizer localization kernel and the bijection `pairing`, both $R$ and $C$ are finite, and finite abelian duality gives $|R|=|C|$.

For a locally trivial one-cocycle $a$ of the dual centre of $I$, `phase` evaluates the character of the transporter class at the cohomology class of $a$. This equals the value of `pairing` on the image of that class in $C$. The image is zero precisely when `lifts` for $a$ is nonempty. In this case every phase is one. Summing over $R$ and reindexing by `pairing` gives a sum over all complex characters of $C$. By orthogonality the result is $|R|$ in the liftable case and zero otherwise.

`sum_of_phase` applies this to a row $v(c)=\operatorname{phase}(a,c)t$. `sum_rows` allows an arbitrary parameter type with cocycles $a_y$ and finitely supported reference values $t_y$. If $v(c,y)=\operatorname{phase}(a_y,c)t_y$, every row is supported on the support of $t$. Interchanging the two finite sums gives

$$
\sum_{c\in R}\sum_y v(c,y)=|R|\sum_{y:\,\text{lifts}(a_y)\ne\varnothing} t_y.
$$

This statement permits weights independent of $c$ inside $t_y$. Identifying the geometric image with the cochain lift condition and establishing the transfer law for the extended factors remain separate from this orthogonality argument.
