# Recovering the two-term parameter from matrix coordinates

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.5, pp. 1235–1236, the parameter of a matching pair has
restriction $\chi$ valued in $\widehat U$ and $(1-\widehat\theta)\chi$
is prescribed. `MatrixParameter.Statement` derives these conditions
and the cocycle equations from torus coordinates of a matrix datum.
It uses the endoscopic subgroup and its conjugation relation of vol. 1,
I.1.5, with the cochain convention of I.1.12.

Fix a Weil projection $q:W\to\Gamma$, the action $\sigma$ of $\Gamma$
on the root datum and a commuting finite order pinned twist. In the
notation of `PairFiniteness.Frame`, write $e$ for the embedding of
$\widehat T$, $\tau$ for the twist matrix and $l_w$ for the matrix
component of the reference lift over $w$. `Compatible` requires
$e(Z(\widehat M))$ to exhaust the matrix centre of the dual group,
the $l_w$ to commute with $\tau$, and $l_w l_v l_{wv}^{-1}$ to belong
to the image of $\widehat T^{\widehat\theta,0}$.

`Coordinates` specifies a matrix $k$ in the ambient dual group and a
torus element $s$ with $k\widetilde s k^{-1}=e(s)\tau$. For each $w$,
the inverse torus factors $t$ for which

$$
 (k^{-1} e(t)^{-1}l_w k,w)\in\mathcal M'
$$

form the coset $f(w)$ modulo the connected fixed torus. The cosets
must vary continuously. These hypotheses specify the intersection
with the chosen torus lifts, without imposing a multiplication rule
on $f$.

The conclusion is that $f$ and the image of $s$ modulo the dual
centre form a cocycle for `TwistedTerms.terms`, aligned with the given
datum by $k$. For $w\in\ker q$ the value $f(w)$ belongs to the image
$\widehat U$ of the dual centre in the first quotient. The matrix
image of $(1-\widehat\theta)f(w)$ equals $b(w)$ for the original
twisting cocycle $b$ of the ambient endoscopic problem. This gives a
common restriction condition across data using the same frame.

The existence of the compatible coordinates in the geometric
correspondence and the identification of the sharp character with
its automorphic counterpart are separate inputs from the endoscopy
of vol. 1, I.1, I.2.7 and I.4.
