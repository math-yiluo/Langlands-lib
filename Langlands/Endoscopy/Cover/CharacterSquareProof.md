# Proof of the character square criterion

`characterSquare` proves `CharacterSquareStatement`. Apply
`RelativeCharacterStatement` with `WeilEvaluationStatement`, taking both
covers to be the same double pushout $R$. Its first conclusion gives the
unique continuous genuine character $\chi$ with parameter $r$.

## The ordinary square

Since the kernel character represents $t$, `TorusCoverAt` gives $t^2=1$.
Thus the extra factor `lCocycle` in the cochain law for $r$ squares to one.
The continuous map $z(w)=r(w)^2$ satisfies the ordinary cocycle law
$$
 z(ab)=z(a)\,(q(a)\cdot z(b)).
$$

Write $i:U\to R$ for the map from the pseudo-universal cover. For $p\in U$,
`HasFiniteParameter` gives the Weil value $\chi(i(p))$ for $(t,r)$.
Multiplying this evaluation by itself gives a value for $(1,z)$. Uniqueness
and the ordinary evaluation rule in `WeilEvaluationStatement` give
$$
 \chi(i(p))^2=L(z)(\pi_U(p)).
$$
For any $l\in R$, choose $p$ over $\pi_R(l)$. Exactness gives
$l=\iota_R(\varepsilon)i(p)$ for a sign $\varepsilon$ (`sign_translate`).
Genuineness gives $\chi(\iota_R(\varepsilon))=\varepsilon$, so
$\chi(l)^2=L(z)(\pi_R(l))$.

## Recognizing the cover

For any double cover with genuine character, the projection and character
value determine an element (`lift_ext`). Two lifts of the same point differ
by a sign, and equality of their character values forces that sign to be one.
If the square descends to $\eta$, every pair $(s,v)$ with $v^2=\eta(s)$
occurs (`match_lift`). Indeed, choose a lift $l$ of $s$. The ratio
$v/\chi(l)$ squares to one, so multiplying $l$ by its image in the kernel
gives a lift with value $v$.

Suppose $\theta$ on a second double cover $E$ also has square descending to
$\eta=L(z)$. The lemma `identify_iff` matches lifts in both directions by
projection and character value. Uniqueness of the matching lift makes the
maps inverse and multiplicative, forces them to fix the signs, and rules out
any other identification. Conversely, if $e:R\to E$ is such an isomorphism,
write each element of $E$ as $e(l)$ and use $\theta(e(l))=\chi(l)$ and
$\pi_E(e(l))=\pi_R(l)$ to transfer the square formula. This argument is
algebraic and requires no topology on $E$.
