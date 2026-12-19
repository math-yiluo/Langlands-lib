# A normalized self-map on the summand supported on the open subgroup

`Langlands.Endoscopy.Tempered.ZeroExtensionCompatibilityStatement` is a consequence of the integral comparison in `WeylRestrictionStatement` for the restriction in Remark D.2.2 of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, p. 182. The underlying integral and self-map are those of pp. 24–25 and 30. The motivating case is an even orthogonal group whose parabolic is contained in the special orthogonal group, with trivial residual orthogonal factor.

Suppose the parabolic subgroup of $P$ lies in the open subgroup $H$ of $G$. Use a parabolic model $Q$ in $H$ with the same radical in the given coordinates. The two Weyl lifts represent the same element of $G$. Assume compatible quotient measures, two `WeylLine` families with common scalar normalization, the smooth dual hypotheses of the comparison and flat lifts through every section at zero on $H$.

Let $p$ identify the full inducing carrier with the connected one. The given intertwiner $j_z$ extends sections by zero, applying $p^{-1}$ to their values on $H$. A flat section for $L$ on $H$ extends to a flat section for $K$ on $G$ because $K\cap H\subseteq L$. Suppose the paired Levi actions satisfy $pA=Bp$. The conclusion is

$$
(\operatorname{Ind}(A)R_0)j_0=j_0(\operatorname{Ind}(B)T_0).
$$

On $H$, compare a flat section with its extension, evaluating at the same element. At $x\notin H$, the entire left coset $Hx$ misses $H$, so the comparison with the zero family gives zero after applying the operator. Together the two evaluations identify the sections. This isolates the operator equality needed before taking traces on the two conjugate pieces at index two. The statement requires extension by zero on the input sections and does not assume preservation of support by the Weyl operators.
