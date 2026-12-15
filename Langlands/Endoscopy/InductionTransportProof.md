# Four laws of normalized induction transport

`Langlands.Endoscopy.InductionTransport.transport` proves
[`TransportStatement`](InductionTransportStatement.md) from the maps in
[InductionTransport](InductionTransport.md). The group and the four spaces of
values lie in independent universes $u,v,w,x,y$.

## Subgroup moduli

For the continuous group isomorphism $e=\alpha|_P:P\to Q$, `modulus` applies
[`Aubert.General.modularCharacter_continuousMulEquiv`](../Representation/Aubert/General/RationalLeviUnimodularityReduction.md).
It gives $\Delta_Q(e p)=\Delta_P(p)$ for the locally compact subgroups themselves.
When the two characters have the prescribed positive square roots as their
complex values, substituting this equality makes the values coincide. Equality
of the underlying complex numbers gives equality in $\mathbb C^\times$.

## Composition on sections and functionals

Write $D$ for `d.pullback`, $T$ for `d.value` and $R$ for right translation.
The formula $Df(g)=T f(\alpha^{-1}g)$ holds by definition. The intertwining
property of $D$ gives $D R(s)=R'(\alpha s)D$ because the target action is
restricted along $\alpha$. Reversing the change uses the inverse already built
into $D$. For a second change $(\beta,S)$ with transport $D'$, evaluation gives
$$
 (D'Df)(g)= S T f\big(\alpha^{-1}(\beta^{-1}g)\big).
$$
This is the formula for the composite change. `composition` uses extensionality
to pass from values to sections and then to linear equivalences.

For corresponding Whittaker data the transport is $D_*\ell=\ell\circ D^{-1}$.
Evaluation on $Df$ cancels $D^{-1}D$. Reversal precomposes with $D$, and both
ways of composing give $\ell\circ D^{-1}\circ (D')^{-1}$ on the last section
space. These equalities follow by evaluating the functionals on arbitrary
sections. They apply to the full spaces of equivariant forms.

## Naturality

For inducing maps $A,B$ and transports $D,D'$ over the same $\alpha$, let
$i,j$ denote the induced maps on the two sides. They act on values by $A,B$.
Evaluating $D'i f=jD f$ at $g$ reduces to $T'A=BT$ applied to
$f(\alpha^{-1}g)$. For the dual claim `naturality` writes an arbitrary target
section as $Df$ by surjectivity. If $\ell=m\circ i$, the square just proved gives
$$
 (D'_*m)(jDf)=(D'_*m)(D'i f)=m(i f)=\ell(f)=(D_*\ell)(Df).
$$

## Left translation

With identity on values and $\alpha=\operatorname{Ad}(\varepsilon)$,
`leftTranslationLaws` evaluates the two substitutions directly. We have
$Lf(g)=f(\varepsilon^{-1}g)$, hence
$$
 Df(g)=f(\varepsilon^{-1}g\varepsilon)=(L R(\varepsilon)f)(g).
$$
The equivalence $L$ intertwines the ordinary right actions. Thus for $n\in U$,
$\ell(LR(n)f)=\ell(R'(n)Lf)=\psi(n)\ell(Lf)$, so precomposition by $L$
keeps the same subgroup and character.

## Origin

These are formal consequences of the chosen maps. The motivating conventions
are those of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, `agikms-2410-13504-v3-pdf`,
`Atobe-Gan-Ichino-Kaletha-Minguez-Shin--Local intertwining relations and co-tempered A-packets--2024.pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
See §§1.2–1.4, pp. 16–18 for the Whittaker datum, normalized covariance and
twisted action. Theorem 1.8.1(1), p. 27 uses $L(\varepsilon)$ on the full
group. The proof of Lemma 2.1.5, pp. 36–37 uses the reverse conjugation
substitution $f(g)\mapsto f(\varepsilon g\varepsilon^{-1})$ on the connected
group. The laws concern transport alone and leave the comparison of Jacquet
integrals and normalized intertwining operators outside their scope.
