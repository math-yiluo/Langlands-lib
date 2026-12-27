# Descent on the two principal images

Fix a proper induction with matrix chart `C`, transfers `D`, a residual representative and the corresponding padded representative. Assume the ambient group is nonarchimedean and second countable, and that the GL block groups and principal groups are second countable. `PrincipalDescent` uses `PrincipalFactors` $F$ for these two representatives, including its three first character relations and its positive expansion. It takes ordered cuts with both matching geometries, upper descent and `LeviRows` for these same choices.

The `generate` field requires `PrincipalSum` on each supported upper test given the upper `OrderedResidual.Result`. This follows, for example, from `PrincipalSum.of_rows` with principal replacements on both orbital families, or `PrincipalSum.of_image` with realization and generation on a reference chart. Only the chosen summands will require links.

Write $L,Q$ for the upper and lower positive sides and $d$ for their sheet index. The positive data include the induced `Cycle` model for the determinant twist `positiveRep` and joint rows detecting the tensor of its character with the lower extended principal character. For each upper positive test $h$ **in the principal image**, `compare` requires a matching principal test $b$ at $L$, principal matches $c_m$ at $Q$ for the remaining tests of $U=F.\mathrm{ct}(h)$, and one expansion $E$ of $d$ times the normalized twisted constant term of $b$. Its contraction must agree on the joint rows with

$$ \sum_m \mathrm{tests}(U.\mathrm{gl}_m)\otimes c_m , $$

where the GL chart uses the inducing character `C.theta`. The lower principal matches remain an assumption on this expansion of the connected test.

Assume the principal cosets are small in the embedding universe. Under `ParabolicChart.InductionTraceStatement`, `PrincipalDescent.linked` proves a link for a pair in the two principal images. Detection annihilates the difference of the two product tests. `Cycle.trace` and `positive_weight` therefore identify $d$ times the upper extended trace with the weighted sum of lower extended traces. On the negative side the common key transports the given principal match with unchanged trace. The proof reindexes these witnesses as in `ResidualPrincipal` and uses `send_pos` for the normalized average.

`PrincipalDescent.descend` applies the linear functional of `LeviRows.row` at each lower regular parameter to a source vector equality. It gives matching of the descended sum by the lower geometry and the support of the residual contraction. This step itself requires neither links nor coset smallness.

`linkedTests_of_principal` assumes these data at every residual representative, coset smallness, the induction trace statement, the ordered residual, image and lifting statements, and ECR2 at the ambient and residual keys. It obtains product character relations at both keys, chooses a principal sum, and uses the upper geometry for its matching, `descend` for lower matching and `linked` for the termwise comparison. The two product relations apply at the chosen length, even when it differs from the length in the initial smooth transfer. This yields `C.LinkedTests D` while leaving the geometric data and character relation inputs to be established in the application.
