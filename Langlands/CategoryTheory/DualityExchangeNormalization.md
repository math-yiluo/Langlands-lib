# Normalizing both Jacquet comparisons at one induction comparison

`Langlands.CategoryTheory.DualityExchange.NormalizationStatement` treats
four **fixed adjunctions**
$$
  b:s\dashv i,\quad a:i\dashv r,\quad b':s'\dashv i',\quad a':i'\dashv r',
  \qquad i,i':M\to C.
$$
Here $b,b'$ are called first and $a,a'$ second. Write composition right
to left. Fix contravariant equivalences $D,d$ on $C,M$ respectively and a
natural isomorphism $\phi:id\simeq Di'$, where $id$ means $i\circ d$.
Use $\eta,\varepsilon$ for units and counits, with subscripts identifying
the adjunction.

## Map identities

For $\rho:rD\simeq ds'$ and $\sigma:sD\simeq dr'$, `Exchanges` is the
conjunction of two unit and two counit identities. For $b'$ to $a$ they
are, at $Y$ in $M$ and $X$ in $C$,
$$
 \rho_{i'Y}\,r(\phi_Y)\,\eta_{a,dY}=d(\varepsilon_{b',Y}),\qquad
 D(\eta_{b',X})\,\phi_{s'X}\,i(\rho_X)=\varepsilon_{a,DX}.
$$
For $a'$ to $b$ they are
$$
 \phi_{r'X}\,i(\sigma_X)\,\eta_{b,DX}=D(\varepsilon_{a',X}),\qquad
 d(\eta_{a',Y})\,\sigma_{i'Y}\,s(\phi_Y)=\varepsilon_{b,dY}.
$$
These use `UnitCompat` and `CounitCompat` with the opposite source
adjunction. In particular a source unit appears in a counit identity.

## Choice and coherence of the transports

`firstToSecond` chooses $R$ with $R^{-1}$ the mate of $\phi$ across
$((b')^{\rm op},a)$. `secondToFirst` chooses $S$ with mate $\phi^{-1}$
across $((a')^{\rm op},b)$. These choices use `InductionMates.mates`.
The two equations for $\rho$ each characterize $\rho=R$, and those for
$\sigma$ each characterize $\sigma=S$. Consequently the unique
postcompositions making a given pair exchange the four maps are
$R\rho^{-1}$ and $S\sigma^{-1}$. This leaves $\phi$ and all four
adjunctions unchanged. If isomorphisms $\beta:D\simeq E$ and
$\alpha:d\simeq e$ carry $\phi$ to a comparison $\theta$ in the sense
$\beta_{i'Y}\phi_Y=\theta_Y i(\alpha_Y)$, they intertwine both normalized
comparisons. This is the pair of `IsLift` conclusions.

For the Bernstein convention take $(i,i')=(i_P,i_{P^-})$, and for
smooth duality take $(i,i')=(i_P,i_P)$. In either case $s,r$ are the
Jacquet functors for $P,P^-$ respectively and $s',r'$ follow the same
rule for $i'$. The result is relative to one oriented induction map.
Applying it to a second induction map need not give the same Jacquet
comparisons. The displayed corrections measure the change from any
previous maps. No triviality of a rotation of four mates is assumed.

## Origin

The two pairs of equations spell out the exchange condition of
Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, `cheng-kaletha-2607-10660-v1`,
`Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
PDF SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
§2.6 pp. 12–14 and proof of Proposition 3.8.3 pp. 42–44. The adjunction
convention is that of Bernstein, *Second adjointness for representations
of reductive p-adic groups*, `bernstein-1987-second-adjointness`,
SHA-256 `03ce91362900d4832bfeac2ee2448f6c0e193b5deebd301f35c25c5f2542f863`,
§§0.1–0.2, pp. 1–2. The characterization and transport clauses are
categorical consequences of the mate correspondence and its naturality.
