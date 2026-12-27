# Principal descent for a component action

Let $p$ be a proper induction at $x$ with residual key $y$. Fix its GL representations, parabolic model, a `MatrixChart` $C$, and transfers $D$. Assume the ambient group is nonarchimedean and second countable and that the GL blocks and the principal GL groups are second countable. For a connected test $h$ at $x$ and distribution $O$ on the GL product, `principalSlice` evaluates the ordinary constant term of $h$ in its GL variable by $O$. The component law of the chart and `descend_zero` ensure connected support at $y$.

`PrincipalContraction` asks for a `PrincipalData.Cycle` from the principal datum at $x$ to that at $y$ with the GL product and its inducing representation, and a family $O_j$ of distributions detecting the ordinary character $\theta$ of that representation. For **every** upper principal match $b,h$ it requires an expansion $E$ of the twisted constant term of $b$ such that for every $j$, partial evaluation of `E.contract` by $O_j$ matches `principalSlice` of $h$ by $O_j$ at the lower principal embedding. The expansion is common to the family. The cycle model, detection and matching of these partial evaluations are hypotheses.

`PrincipalContraction.residual` assumes the twisted induction trace statement and ECR1 at $y$. Write $U$ for the lower extended character and $V$ for the lower packet distribution at representative zero. Lower ECR1 applied to each row, together with `occurrenceForm_apply`, yields

$$
  (O_j\otimes U)(E.\mathrm{contract})=(O_j\otimes V)(C.\mathrm{coords.constant}(h)).
$$

Tensor Fubini permits evaluation in either order. Apply detection to the difference of the two partial evaluations by $U$ and $V$ to replace $O_j$ by $\theta$. On the left `Cycle.trace` with scalar one gives the upper extended character at $b$. On the right the result is $V$ on `C.residualMap` of $h$.

`PrincipalContraction.action` adds second countability of the residual group, a component action on the induced representations and the ordinary induction trace statement. By `action_pad` at zero the residual value equals the normalized action trace at zero on $h$, with the Arthur shift built into that trace. This gives the principal comparison in `MixedTests`. Finally `PrincipalContraction.ecr1` assumes a marking of the action whose packet matches the table packet at $x$ by reindexing the occurrences. `Marking.distribution` and `distribution_of_matches` then identify the trace with the table packet distribution and give ECR1 at $x$. Neither step uses an upper ordered character relation.
