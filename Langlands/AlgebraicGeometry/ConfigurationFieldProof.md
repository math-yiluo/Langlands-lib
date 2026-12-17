# Descent of marked points with a coheight bound

`Langlands.AlgebraicGeometry.configurationField` proves
`ConfigurationFieldStatement`. The pointwise estimate accounts for the
$n$ moving points in the codimension argument of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, Proposition 5.7.2, pp. 103–104, as explained in
[the statement](ConfigurationField.md).

Given a smooth curve $X\to B$, form $C=X^n_B$ by induction. For $n=0$
take $B$ with its identity map. Each further factor gives a pullback
$C\times_B X$ whose projection to $X$ has the previous relative dimension.
Composing with $X\to B$ adds one. The induction also produces a map
$v:\operatorname{Spec}\Omega\to C$ with all the specified projections.

By `Scheme.SpecToEquivOfField`, $v$ determines a point $c\in C$ and a
map $\kappa(c)\to\Omega$. Let $K$ be an algebraic closure of $\kappa(c)$.
`IsAlgClosed.lift` extends the map to an embedding $K\to\Omega$. Thus $v$
factors through $\operatorname{Spec}K\to\operatorname{Spec}\kappa(c)\to C$.
Projecting this last composite gives the descended base point $t$ and
marked points $y_i$. If two $y_i$ agree, their pullbacks to $\Omega$ agree,
so their indices coincide. This uses distinctness as morphisms, even when
their images in the underlying space of $X$ coincide.

Write $p:Z=A\times_B C\to A$ and $q:Z\to C$ for the projections. The map
$p$ is smooth of relative dimension $n$ by base change. Pasting the
pullback squares for $Z_c$ and $Z$ identifies $Z_c$ as the pullback of
$A\to B$ along $\operatorname{Spec}\kappa(c)\to B$. Hence the induced map
$g:A_K\to Z_c$ is a base change of
$\operatorname{Spec}K\to\operatorname{Spec}\kappa(c)$ and is integral.
Apply `incidenceProjection` with this $g$ and the identity of
$A_K$ as the flat evaluation. For $z\in A_K$ with image $w\in Z$ this gives

$$
\operatorname{coht}(z)\leq\operatorname{coht}(w)
\leq\operatorname{coht}(p(w))+n.
$$

The pullback construction gives $p(w)=\operatorname{pr}_A(z)$. Only local
noetherianity of $A$ is used here, with no finite type condition on $A\to B$.
