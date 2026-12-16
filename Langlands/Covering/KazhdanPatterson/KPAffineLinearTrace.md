# The trace of a single affine character on the linear group

`kpAffineLinearTrace` proves `KPAffineLinearTraceStatement`. Let $F$ be a
nonarchimedean local field and $G=\mathrm{GL}_{m+1}(F)$ with Borel Haar
measure $\mu$. Take a uniformizer, a nontrivial residue additive character
and a constant nonzero residue weight. For the associated affine test
$\varphi$ on the Iwahori radical $I^+$ extended by zero, and an irreducible
admissible complex representation $\rho$ of $G$,
$$
\operatorname{tr}\rho(\varphi)\in\{0,\mu(I^+)\}.
$$

## Proof

`IsKPCharacterTest.trace_zero_or_volume` treats a compact open subgroup
$H$ of a totally disconnected locally compact Hausdorff group with a
two-sided Haar measure. Suppose conjugation by $R$ sends $H$ into itself
and fixes its character there, and every intertwiner has the form
$zR^k u$ with $z$ central, $k$ a natural number and $u\in H$.

By `kpCompactCharacterTrace`, the trace equals the subgroup volume times
the dimension of the inverse character space $S$. If $S\ne 0$, choose a
nonzero eigenvector $v$ of $\rho(R^{-1})$ on this finite-dimensional
space. Write $T=\rho(\varphi)$. For $a\in H$, right translation gives
$\varphi(a)T\rho(a)=T$. If $ag=gb$ for $a,b\in H$, then both
$\varphi(a)$ and $\varphi(b)$ take $T\rho(gb)v$ to $T\rho(g)v$ by scalar
multiplication. Consequently $T\rho(g)v\ne 0$ implies that $g$ intertwines
the character.

Each of the three factors of an intertwiner preserves the line spanned
by $v$, using `admissibleSchur_centralCharacter` for the central factor.
Since $T$ acts on $S$ by the positive subgroup volume, every vector in
the orbit of $v$ is mapped into this line by $T$. Irreducibility gives
that the orbit spans, so $S$ equals the line. This proves the trace
alternative.

For the linear group use `BaseChange.generalLinear_isMulRightInvariant`,
`kpAffineRotation_properties` and `kpAffineIntertwining`. This internal
calculation supplies the multiplicity bound for a single affine test.
