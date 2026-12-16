# Sign labels and matching of compact elliptic extensions

`Langlands.Endoscopy.Real.realEllipticLabel` proves
[`RealEllipticLabelStatement`](RealEllipticLabelStatement.md). Write
$D=\{\pm1\}^{m+1}$, $A=\{\pm1\}$ and $T=(S^1)^{m+1}$. The hypothesis is
that $(p,q)\colon C\to D\times A$ is a group isomorphism.

## Recovering a label from a character

For $z,d\in D$ write $B(z,d)=\prod_{i\,\colon z_i=-1} d_i$, viewed in
$\mathbb C^\times$. Let $e_i$ be negative at $i$ and positive elsewhere.
Then $B(z,e_i)=z_i$ by `signLabel_single`, which gives the injectivity
proved in `signLabel_injective`.

For surjectivity, `signLabel_bijective` starts from a character $\chi$ of
$D$ and forms $t_i=\chi(e_i)$. Since $e_i^{-1}=e_i$, the tuple $t$ is fixed
by inversion. The lemma [`ellipticSigns_range`](RealTorusCentralizerStatement.md)
therefore gives a sign vector $z$ whose complex coordinates are $t_i$.
The characters $B(z,-)$ and $\chi$ agree on each coordinate subgroup,
since its only elements are $1$ and $e_i$. Every sign vector is the product
of its single-coordinate factors, so `MonoidHom.pi_ext` gives equality on $D$.

On $\ker q$, the map $p$ is injective because the second coordinate is
constant and $(p,q)$ is injective. Lifting $(d,1)$ proves surjectivity.
Pullback along this isomorphism is a bijection on characters. Composing it
with $z\mapsto B(z,-)$ proves `kernelLabel_bijective` for
$\eta_z=B(z,p(-))|_{\ker q}$.

## Transporting the matching

Lifting $(1,a)$ proves $q$ surjective. Hence
[`realEllipticCharacter`](RealEllipticCharacterProof.md) supplies the unique
matching $F$ for the trivial kernel label at the shifted weight
$b=\operatorname{stableWeight}(k)-\operatorname{torusRho}(m)$. Subtraction
is in the natural numbers, and $k$ is arbitrary.

For a character $r$ of $C$ extending $\eta_z$, the equivalence `removeLabel`
sends $r$ to $R_z(r)=r/B(z,p(-))$, which is trivial on the kernel. Its inverse
multiplies by the same inflated character. Thus `Equiv.equivCongr` sends a
candidate matching $E$ to $E\circ R_z^{-1}$, leaving the torus side unchanged.
By `matchesLabel_iff`, the condition
$$
r(s)\,E(r)(t,q(s)^{-1})=B(z,p(s))\,\xi_b(t)
$$
for every $r,s,t$ is equivalent to `MatchesElliptic` for this composite.
Here $\xi_b$ is `ellipticCharacter b`. Consequently `Equiv.existsUnique_congr`
transports both existence and uniqueness, giving $E=F\circ R_z$.

This calculation concerns the extension fibres in the setting of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–197
(`agikms-2410-13504-v3-pdf`). The opposite components follow Kaletha–Mezo,
Proposition 5.1.1, p. 31, and the shifted torus character corresponds to
the step before tensoring back in Corollary 5.2.4, p. 35
(`kaletha-mezo-2605-06922-v1-pdf`). Identifying the coordinate formula with
the normalized Tate–Nakayama pairing and selecting labels for a real form
are separate questions.
