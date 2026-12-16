# Matching compact elliptic characters on opposite components

`Langlands.Endoscopy.Real.realEllipticCharacter` proves
[`RealEllipticCharacterStatement`](RealEllipticCharacterStatement.md).
This is the compact torus calculation for the extension comparison in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–197
(`agikms-2410-13504-v3-pdf`). The opposite components follow the convention
of Kaletha–Mezo, Proposition 5.1.1, p. 31, and the trivial label gives the
torus extension used in the proof of Lemma 5.2.5, p. 36
(`kaletha-mezo-2605-06922-v1-pdf`). The calculation concerns the explicit
norm identity before passage to discrete series.

## Constructing the bijection

Write $q:C\twoheadrightarrow A$ for the given surjection onto the signs.
By `MonoidHom.domRestrict_eq_one_iff`, restricting a character $r$ to the
trivial character on $\ker q$ means exactly $\ker q\subseteq\ker r$.
Thus `MonoidHom.liftOfSurjective` identifies these labels with characters
$\nu$ of $A$ by $r=\nu\circ q$. This uses neither finiteness nor
commutativity of $C$.

Let $b=\operatorname{stableWeight}(k)-\operatorname{torusRho}(m)$.
Its last coordinate is zero by definition, so `ellipticExtensions` takes
$\nu$ to the continuous extension $E(r)(t,a)=\xi_b(t)\nu(a)$.
Here $\xi_b$ is `ellipticCharacter b`. The subtraction is in the natural
numbers and the argument works for every tuple $k$.

The inverse of this composite bijection restricts an extension $P$ to the
component subgroup and pulls the result back along $q$. In particular,
$$
E^{-1}(P)(s)=P(1,q(s)),\qquad E(r)(1,q(s))=r(s).
$$

## Matching and uniqueness

By `EllipticExtension.evaluate` and the second equality above,
$$
r(s) E(r)(N(z),q(s)^{-1})
=r(s)\,\xi_b(N(z))\,r(s)^{-1}
=\xi_b(N(z)).
$$
Unfolding `shiftedSection`, `ellipticCharacter_pullback` identifies this
last value with the required product of coordinates of the Weil section.

For any other matching $F$, `MatchesElliptic.component` gives
$F(r)(1,q(s))=r(s)$ for every $s$. By the inverse formula this says
$E^{-1}(F(r))=r=E^{-1}(E(r))$. Injectivity of $E^{-1}$ gives equality
on each label, hence $F=E$.
