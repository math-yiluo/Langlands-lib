# Composing exchanges of first and second adjointness

`Langlands.CategoryTheory.DualityExchange.CompositeMatesStatement` isolates
the calculation for the two composites in the proof of Cheng–Kaletha,
Proposition 3.8.3. Composition here is right to left. Take adjunctions

$$
a' : i' \dashv r',\qquad b : s \dashv j,\qquad a : i \dashv r,
$$

with $i',j,i:M\to C$. Suppose contravariant endofunctors $D,E$ on $C$
and $d,e$ on $M$ have comparisons

$$
\theta:jd\simeq Di',\quad \chi:sD\simeq dr',\qquad
\phi:ie\simeq Ej,\quad \psi:rE\simeq es.
$$

The two hypotheses say that across $(a'^{\rm op},b)$ the mate of
$\chi$ is $\theta^{-1}$, and across $(b^{\rm op},a)$ the mate of
$\phi$ is $\psi^{-1}$. These are comparisons of specified maps.

The first conclusion rewrites the first hypothesis across $(a',b^{\rm op})$.
The forward map on the left adjoints now has components
$(\theta_X^{-1})^{\rm op}$ and its mate has components $\chi_Y^{\rm op}$.
The second conclusion pastes this square with the other one. The two
instances of `composite` give the comparisons for $ED$ and $ed$,

$$
 iedX \xrightarrow{\phi_{dX}} EjdX \xrightarrow{E(\theta_X^{-1})} EDi'X,
 \qquad
 rEDY \xrightarrow{\psi_{DY}} esDY \xrightarrow{e(\chi_Y^{-1})} edr'Y.
$$

The mate of the first is the inverse of the second. Lean uses `rightOp`
for the first factor of each covariant composite. The inverse inside each
arrow reflects contravariance.

For the parabolic convention, take $i=i_P$, $r=r_{P^-}$, $i'=i_{P^-}$
and $r'=r_P$. Write $B$ for cohomological duality and $V$ for smooth
duality, and use the corresponding dualities on the Levi.

| $D$ | $E$ | middle adjunction $b$ | composite |
|---|---|---|---|
| $V$ | $B$ | $r_{P^-}\dashv i_{P^-}$ | $BV$ |
| $B$ | $V$ | $r_P\dashv i_P$ | $VB$ |

This statement concerns pasting only. In a lifting argument one must also
compare the actions on the induction–restriction composite for the chosen
Levi isomorphism. The statement makes no assertion about a disconnected
group or the existence of such a lift.

## Origin

The calculation is a categorical consequence of the formula for
`CategoryTheory.mateEquiv` and its vertical composition law
`CategoryTheory.mateEquiv_vcomp`. The parabolic interpretation uses
Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, `cheng-kaletha-2607-10660-v1`, `Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
PDF SHA-256
`4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
§2.6 pp. 12–14 and proof of Proposition 3.8.3 pp. 42–44.
The formula spells out the two composites in that proof as a general
lemma about categories. The second adjunction convention agrees with
Bernstein, *Second adjointness for representations of reductive p-adic
groups*, `bernstein-1987-second-adjointness`, SHA-256
`03ce91362900d4832bfeac2ee2448f6c0e193b5deebd301f35c25c5f2542f863`,
§§0.1–0.2, pp. 1–2.
