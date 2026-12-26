# Rational contraction on the Kostant slice

`Langlands.Endoscopy.Tempered.KostantContractionStatement` gives a way to
locate the rational orbit used in the regular coefficient comparison of
AGIKMS, Appendix D.4, pp. 188–189. It is a consequence of the square action
on the split Kostant slice, formulated using `Ngo.principalGm` and
`Ngo.InKostantSlice`. It applies in particular to the incidence condition of
[ClassicalIncidentChoiceStatement](ClassicalIncidentChoiceStatement.md).

Let $F$ be a field equipped with a ring topology, and $K$ an extension field. Fix a split pinning $p$ over $K$
in good characteristic. Let $M$ act on a topological $F$-module $V$ which
admits an injective $F$-linear map $J$ into the split Lie algebra with
scalars restricted to $F$. Assume that $\alpha(t)\in M$ acts through $J$
as the adjoint action of the principal cocharacter at $t\in F^\times$.
Let $x,y\in V$ map to the lowering vector and a point of the Kostant slice,
respectively. If $s\in F^\times$ and $(s^2)^n\to 0$, then

$$
(s^2)^n\,\alpha(s^n)y\longrightarrow x.
$$

Suppose that a family $X_i$ meets every orbit in a fiber $\chi^{-1}(b)$
containing $y$. Assume $i_0$ is the unique index for which $x$ belongs to
the closure of the set of all $(s^2)^n g^{-1} X_i$ with $n\ge 0$ and
$g\in M$. Then some $g\in M$ sends $X_{i_0}$ to $y$. No topology on $K$
or continuity of a projection from the split Lie algebra is required.
