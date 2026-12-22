# Spectral selection at one outside level

This is a derived step for the multiplier argument in Arthur, *A stable trace formula III*, §4, pp. 44–46. It combines `UniformLevel` with the character and trace results of `CharacterAction` and `ProjectedLimit`.

Fix a level $L$ containing the archimedean places, assume the central domain closed and the group scheme locally of finite type, and take an ordinary adelic test $f$ in `ambientLevel L`. For a linear archimedean operator $T$ satisfying `PreservesArch`, `levelPower` is the linear map taking $f$ to
$$
g_n = \operatorname{atLevel}_L((\operatorname{levelAction}_L T)^n f).
$$
Thus $g_0=\operatorname{atLevel}_L(f)$, and every $g_n$ belongs to the same central test space at $L$. The projection of its chosen lift equals the projection of the norm-one restriction of the ambient transform, by `project_levelPower`.

For a connected reductive group and Haar measure on the norm-one subgroup, assume the archimedean scalar law `ArchScalar` with scalar $c$ on a unitary model. Induction using `integral_restrict` gives the factor $c^n$ on the integrated operator of the restricted ambient transform. For a unitary class with the specified central character and a compatible quotient measure, `integrated_congr` then transfers the equality to the chosen lifts of $g_n$ and $g_0$. If the operator for $g_0$ is trace class, the trace-class property and the same scalar identity for characters follow for every $g_n$. This argument only compares integrated operators of lifts.

For a trace family $B$ on a spectral set $s$, take a central averaging quotient satisfying the invariance, probability, triviality and character conditions of `projected_limit`. Assume the translate estimates on the lifts of the $g_n$ and scalar laws for all classes in the central support. Wherever the character at $g_0$ is nonzero, let the scalar equal one on $r$ and have norm strictly below one off $r$. Then `projected_level_limit` gives
$$
\lim_{n\to\infty} B_{s}^{\mathrm{proj}}(\operatorname{lift}_L g_n)
= B_{s\cap r}^{\mathrm{proj}}(\operatorname{lift}_L g_0).
$$
The estimate at $n=0$ supplies the initial trace-class hypothesis for each class. The character identity gives the multiplier powers in the absolutely convergent expansion, so the limit follows from `TraceFamily.projected_limit`.
