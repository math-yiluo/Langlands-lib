# Conjugacy of the relative transfer factor for an inner form

`Weil.innerFormRelativeFactorConjugacyCharZero` proves
[`Weil.InnerFormRelativeFactorConjugacyCharZeroStatement`](WeilInnerFormCharZero.md).
Let $F$ be a nonarchimedean local field of characteristic zero with separable
closure $K$. Write $G$ for the quasi-split group and $G'$ for its inner form.
Fix the ordinary local Weil transfer data, the twist $\psi$, a cochain $u$
realizing it and a reference pair $(\bar\gamma_H,\bar\gamma_G)$. Assume
$\gamma_G,\bar\gamma_G\in G'(F)$ are strongly regular. Replacing the first
pair by
$$
(\gamma_{H,1},\gamma_{G,1})=(a\gamma_Ha^{-1},g\gamma_Gg^{-1}),
\qquad a\in H(K),\quad g\in G'(F),\quad \gamma_{H,1}\in H(F),
$$
preserves the [relative value](InnerForm.md) whenever both values are
witnessed. `Inner.conjugacy` uses the pointwise twist identity in the
witnesses. The additional hypothesis `IsBaseChangePointIso` of the statement
is unnecessary for this comparison.

This is the relative form of Langlands–Shelstad, *On the definition of
transfer factors* (1987), Lemma 4.1.C, pp. 29–30 of the retained PDF
`langlands-shelstad-1987-definition-transfer-factors` (SHA-256
`ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`).
We compare the two products of §3.7 directly. For choices $c,c'$ at the
first and reference pairs and quotient torus $U$, write
$$
Q=\Delta_I\Delta_{II}\Delta_{III_2}\Delta_{IV},\qquad
R_U=\Delta_{III_1}=\langle[z],s_U\rangle,\qquad
r=\frac{Q(c)}{Q(c')}R_U.
$$
Here $z$ is the image of the inverse first twisted coordinate and the
reference coordinate in the quotient of §3.4, p. 26. This order determines
the signs in the cancellation below.

## Transporting the endoscopic inclusion

`stable_inner` uses the two given witnesses to identify the centralizers
of $\gamma_H$ and $\gamma_{H,1}$. To apply `endoscopicCentralizerLeTorus`
we need strong regularity of the two quasi-split images. For the first
image we transport the centralizer of $\gamma_G$ along $\psi$ and the
witnessed conjugation. For the second we first conjugate by $g$.
[`LocalConjugacy.reembed`](WeilLocalConjugacyProof.md) then gives a new
inclusion of the original endoscopic torus in $H$, conjugated by $a$ on
$K$-points. It takes the original torus point to $\gamma_{H,1}$.

`move_inner` keeps the ambient torus, embedding into it and splitting data,
so $\Delta_I$ stays fixed. `root_sets` preserves the subset of roots from
$H$ in $\Delta_{II}$ and the endoscopic discriminant in $\Delta_{IV}$.
The ambient discriminant is unchanged. `reindex` transports the endoscopic
root data and preserves $\Delta_{III_2}$. Finally, the relative cocycle
and quotient stay fixed. Multiplying the first endoscopic conjugator in
`IsSUElement` by $a$ or $a^{-1}$ proves both directions of the equality
of value predicates in `reembed_rel`. Hence the chosen $R_U$ also stays
fixed. We now have a witness for $r$ at $(\gamma_{H,1},\gamma_G)$.

## Comparing the two choices on the inner form

Write $c,c'$ for these transported choices and $b,b'$ for the arbitrary
choices witnessing the final value, with quotient $V$. Let $P:G_{\rm sc}\to G$
be the cover map, and $h,d$ the first conjugators in the two relative
invariants. Suppressing the inclusion of the target torus $T_b$,
`rational_side` factors
$$
M=P(d)\psi(g)P(h)^{-1}=sP(k),\qquad s\in T_b(K),\quad k\in G_{\rm sc}(K).
$$
Since $s$ commutes with the target image, $P(k)$ carries the first
quasi-split image to the second. Conjugation by $k$ induces an isomorphism
$f:T_{c,\rm sc}\to T_{b,\rm sc}$. Put $A_\sigma=k\sigma(k)^{-1}$ and let
$w$ be its pairing with the restriction of $s_{T_b}$ to the dual of
$T_{b,\rm sc}$. By [`quasiSplitPart_transport`](WeilInnerTransport.md),
quasi-split independence gives $Q(b)=Q(c)w$. On the reference side the
point stays fixed but the choices may differ. The same calculation in
`one_side` gives a cocycle $A'$ and $Q(b')=Q(c')w'$.

### Recovering the first coordinate change

Let $x_\sigma=h u_\sigma\sigma(h)^{-1}$ and
$y_\sigma=d u_\sigma\sigma(d)^{-1}$ in their respective preimage tori.
The first coordinate changes by $B_\sigma=f(x_\sigma)^{-1}y_\sigma$.
The two torus transports [descend](WeilInnerQuotient.md) to $m:U\to V$.
Writing $p,p'$ for the maps to $V$ and $z,t$ for the two relative cocycles,
`relative_point` and `change_coordinate` give
$$
t=m(z)\,p'(A')\,p(B)^{-1}.
$$
The antidiagonal kernel makes $p$ injective on $K$-points, since an element
of the kernel with second coordinate $1$ has first coordinate $1$ as well.
Thus `recover` deduces the cocycle identity and local constancy of $B$ from
$p(B)=m(z)p'(A')t^{-1}$. No local constancy assumption on $u$ is needed.

### Comparing the pairings

Let $J:T_{b,\rm sc}\to T_b$ be the projection. For $X=\psi(g)$ the twist
identity and rationality of $g$ give $X P(u_\sigma)=P(u_\sigma)\sigma(X)$.
Substituting this into the projected coordinate change gives
$$
J(B_\sigma)=M\sigma(M)^{-1}=s\,J(A_\sigma)\,\sigma(s)^{-1}.
$$
Thus `mapped_rational` proves equality in $H^1(F,T_b)$. This avoids the
kernel assertion in the proof on pp. 29–30. The ordinary local condition
of §1.2(iv)(a), p. 5, permits a central adjustment of the dual element.
[`LocalConjugacy.fixed_lift`](WeilLocalConjugacyProof.md) gives a Galois-fixed
point of $\widehat T_b$ with the same restriction as $s_{T_b}$. Functoriality
along $J$ and uniqueness of the Tate–Nakayama value therefore give the same
pairing $w$ for $B$ as for $A$.

Finally [`dual_pullback`](WeilInnerDual.md) gives $s_U=m^*s_V$. The
restrictions along $p,p'$ are those used for $w,w'$. Pairing the displayed
identity for $t$ now gives $R_V=R_Uw'w^{-1}$. Consequently `cancel_pairings`
proves
$$
\frac{Q(b)}{Q(b')}R_V
=\frac{Q(c)w}{Q(c')w'}R_Uw'w^{-1}
=\frac{Q(c)}{Q(c')}R_U.
$$
Only the units $w,w'$ are cancelled. The proof compares arbitrary choices
directly using the transport lemmas of the inner-form independence proof.
