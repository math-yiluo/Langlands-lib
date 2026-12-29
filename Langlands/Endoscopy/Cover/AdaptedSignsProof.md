# Transport and comparison of adapted matrix points

`Langlands.Endoscopy.Cover.adaptedSigns` proves `AdaptedSignsStatement`.

Write $g_w=\omega_w^{-1}\delta(q(w))$. Every root index is $v a$ for a
Weyl element $v$ and simple index $a$. By `IsWeakChevalley.conj_tits`,
$Z_{v a}$ agrees up to inversion with the conjugate of $Z_a$ by $n(v)$.
Conjugation by $s(w)$ takes $n(v)$ to $n(g_w v g_w^{-1})$ by
`TwistData.section_tits` and takes $Z_a$ to $Z_{g_w a}$ up to inversion
by `TwistData.conj_root`. A second use of `conj_tits` gives the signed
point at $g_w v a$. Applying the Tits lift of $\omega_w$ now gives
$\delta(q(w))v a$ as the target index.

For the restriction, choose ambient indices $k,l$ matching the source
$\pi(w)^{-1}i$ and target $i$. The coweight map of $\delta(q(w))$ is the
inverse lattice action, so it carries the coroot at $l$ to the coroot at
$k$. Injectivity of the coroot map identifies $l$ with $\delta(q(w))k$.
The signed equalities at the two endpoints give the desired relation.

For the final equivalence, `IsWeakChevalley.unique_sign` identifies the
two ambient signed pairs at each matching index. Thus the second family
is adapted exactly when its unit points agree up to inversion with the
first. Inversion of the unit point is evaluation at $-1$. This gives
signs $d_i$ of square one. For any $r\ne0$, `simpleValues_surjective`
provides a torus element with every simple root value equal to $r$.
Conjugation by this element extends the unit point identities to
$U'_i(r)=U_i(d_i r)$. Both homomorphisms take zero to the identity.
Conversely, the rescaling identity at one gives the signed equality
because a complex unit of square one is $1$ or $-1$.
