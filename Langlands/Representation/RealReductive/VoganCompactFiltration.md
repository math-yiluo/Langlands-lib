# Word length on compact relative chains

`compactFiltration` starts with the span of the compact symbols.
At each step it adds the images of the preceding subspace under all
ambient Lie algebra elements. The sum of the levels is Lie stable,
hence stable under the enveloping algebra by `envInduction`. The
spanning test `compactWord_ext` applied to a quotient map proves
`compactFiltration_exhaustive`.

In chain degree $n+1$ write $F_m$ for this filtration and $E(a)$ for
`CompactJet.euler` at parameter $a$. If $Y$ lifts the image of $a$
under the field map, `euler_sub_mem` says that $E(a)-Y$ preserves
$F_m$. For $m=0$ this is `euler_symbol_mod` with the quotient by
$F_0$. Commuting $E(a)-Y$ past $X$ adds a Lie bracket and a term
$-E(\iota(X)a)$. The latter can again be replaced by a Lie action
modulo the previous level, which proves the induction step.

The internal exactness argument uses the following consequence.
Put $D=E(1)$. If a subspace $M$ contains $z$ whenever it contains
$(D-r)z$ for a positive integer $r$, then $M$ is the entire space
(`eq_top_of_shiftClosed`). In fact, restricting this implication to
$z\in F_m$ suffices to prove $F_m\subseteq M$. The base case follows
from the scalar $n+1$ on symbols. Given the implication on $F_{m+1}$,
first obtain $F_m\subseteq M$ by induction. If the jet projection sends
$X$ to $cX$ with $c=0$ or $1$, then
$$
(D-(r+c))Xz-X(D-r)z\in F_m \quad(z\in F_m)
$$
by the commutator identity and `euler_sub_mem`. Hence the inverse image
of $M$ under $X$ satisfies the implication on $F_m$. Induction puts
$XF_m$ in $M$. Splitting each $X$ into its projection and the remainder
covers all Lie algebra directions.
