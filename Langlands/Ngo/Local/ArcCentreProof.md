# Constant central sections along the arc

`Langlands.Ngo.Local.arcCentre` proves [`ArcCentreStatement`](ArcCentre.md).
It makes explicit the use of central representatives in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, Proposition 3.9.7 (p. 53).
The proof takes `KostantCentralizerComponentsStatement` as a hypothesis,
including the surjectivity on components from Corollary 2.3.2 (p. 32).

Write $R=K[[t]]$, $F=K((t))$ and $H$ for the pullback of the regular
centralizer to the disc. Choose a scheme-theoretic centre $z:Z\to G$
using `schemeTheoreticCenterExistence`. The closed immersion into the
smooth group $G$ makes $Z$ locally of finite type over $K$.
For $X$ the character lattice and $Q$ the span of the roots,
`pinnedCentrePoints` supplies a bijection
$$
s:\operatorname{Hom}(X/Q,K^\times)\longrightarrow Z(K).
$$
Let $u_\psi\in H(R)$ be the image of $s(\psi)$ by the constant section
construction for the centre map to the regular centralizer.

## Reduction

The closed point of the arc is a $K$-point of the characteristic base.
Indeed, `scalar_composite` identifies the composite structure map, and
`residue_composite` uses the fact that taking the constant coefficient
splits the inclusion of constants. At that point the assumed Kostant
component theorem gives surjectivity on components of the centre map.
Applying `centralReduction` and then surjectivity of $s$ shows that the
$u_\psi$ meet every reduction component of $H$.

## Character formula

`constant_projection` uses naturality of base change of sections and the
factorization of $z$ through the regular centralizer. It shows that the
projection of $u_\psi$ to $G$ is the extension of $z(s(\psi))$. The torus
point supplied by `pinnedCentrePoints` has this same image after extension
to $R$ and is central in $G(R)$.

For each $m\in X$, `integral_character` applies `Cameral.IsComparison.center`
to this torus point. The tensor equivalence for base change carries the
resulting constant tensor to the corresponding one for the cameral algebra
$C_a$ on the disc. Substituting the value of $m$ on the torus point gives
$$
  1\otimes \iota_R(\psi(m\bmod Q))\quad\text{in } C_a\otimes_R R,
$$
where $\iota_R:K\to R$ includes the constants. Equality on all characters
identifies the integral comparison with `weilCentre`.

By `normalizedLoops` the comparison of the section loop is the restriction
of this integral point to $F$. The lemma `weilCentre_natural` transports
the formula along $R\to F$. The image in $F$ of a constant power series
is the same Laurent series as the direct image under $K\to F$, giving the
required generic character.
