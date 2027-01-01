# Transfer of a common regular coefficient

`RegularCountStatement` generalizes the regular coefficient calculation in
AGIKMS, Appendix D.3, pp. 183–188. The regular orbits on the endoscopic
side may all have the same weighted count \(m\in\mathbb C\), including
values other than one.

Use the character families \(\pi,\sigma\), Haar measures \(\mu,\nu\) and
matching relation \(M\) of [`RegularTest`](RegularTest.md). In particular
assume the local expansions, eventual matching, Fourier and orbital
transfer, linear independence on the source, identification of the
specified coefficients with Whittaker indicators, and the comparison
of forms and factors in that structure. Let \(c_a,t_b\) be complex
weights and assume equality of the weighted character distributions on
all matching pairs. Suppose that for each target regular index \(r\),
\[
 \sum_b {\bf 1}_{\operatorname{Hom}_{U'_r}(\sigma_b,\chi'_r)\ne0}\,t_b=m .
\]
Then the source satisfies
\[
 \sum_a {\bf 1}_{\operatorname{Hom}_{U}(\pi_a,\chi)\ne0}\,c_a=m .
\]
Here the indicators record existence of a nonzero functional. With unit
weights on the target this hypothesis permits several generic indices
and requires only their number to be independent of \(r\).
