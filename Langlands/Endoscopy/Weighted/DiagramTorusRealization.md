# Realization of the source parameter by conjugate tori

The matching of Lie parameters in Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §§5.1–5.4, uses a torus in the first
centralizer. `DiagramTorusRealization` records a monomorphic embedding
$j:S\to M$ and an isomorphism $c$ from $S_K$ to the pinned torus over
$K$. A point $a$ of $M$ over $K$ induces that isomorphism by conjugation.
Pullback by $c$ gives the coordinates on the characters of $S_K$.

For $X$ in the rational Lie algebra of $S$, suppose that the character
differentials agree with the toral point $z$. Then `mem` puts $dj(X)$
in the [stable toral class](StableToralClass.md) at $z$. Extend $X$ to
$K$ and apply $dc$. Evaluation of a character of the pinned torus on
this dual-number point amounts to precomposing the character by $c$.
By the [adjoint base change formula](ToralConjugationProof.md),
conjugating the extended $dj(X)$ by $a$ is the differential of the
inner automorphism after extension. Commutation of the target map with
field extension and the conjugation identity identify the result with
the inclusion of $dc(X_K)$.

`DiagramLieData.parameter_of_match` uses this witness at the first
coordinates of a [shifted torus exponential](DiagramTorusMatch.md).
Regularity comes from the shifted group point. Given a rational central
element realizing the last coordinate, the stable class at the barred
coordinates together with that element is a [Lie parameter](DiagramLieParameter.md)
for $dj(X)$. This uses the specified geometric conjugation and does
not assert existence of a conjugator over the given extension.
