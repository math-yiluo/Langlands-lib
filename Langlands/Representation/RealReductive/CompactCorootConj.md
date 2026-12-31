# Conjugation of compact coroots

For a split Cartan in the complexified compact Lie algebra assume the Cartan
is stable under compact conjugation $c$. The following facts relate the real
structure in `VoganCompactFlag` to the normalized brackets in
`RegularReflectionOrbit`.

For a nonzero root vector $e$, the complex trace form pairs $e$ nontrivially
with $ce$ because on the compact algebra conjugation is minus the adjoint.
The bracket identity for conjugation and invariance of the trace form now give
$\overline{\alpha(ct)}=-\alpha(t)$ for any root $\alpha$. Conjugating and
swapping the two vectors realizing its normalized bracket therefore presents
$-c h_\alpha$ as a normalized coroot for the same root. Uniqueness gives
$c h_\alpha=-h_\alpha$. Since the coefficients defining `corootDirection`
are real, conjugation also negates every such direction.
