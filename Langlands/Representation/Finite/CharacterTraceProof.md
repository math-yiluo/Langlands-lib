# Projection to a character space and the trace of each power

`Langlands.FiniteCharacter.characterTrace` proves `CharacterTraceStatement`
from `Langlands.Representation.Finite.CharacterTrace`. Let $\rho$ be a
finite-dimensional representation of a finite group $G$ over a field
$K$ of characteristic zero, and let $\chi:G\to K^\times$ be a character.

The lemma `projector_mem` checks the eigenvector equations. To move the action
of $h$ from the operators to the weights, reindex the sum by $g\mapsto gh$.
Then $h(gh)^{-1}=g^{-1}$ and $\chi(gh)=\chi(g)\chi(h)$. On a vector of the
character space every term $\chi(g)\rho(g^{-1})$ acts as the identity. Since
the positive integer $|G|$ maps to a nonzero scalar in characteristic zero,
the normalized sum fixes the vector. This gives `projector_isProj`.

Assume $F\rho(g)=\rho(\sigma g)F$ for automorphisms $F$ and $\sigma$ of
the space and group respectively, with $\chi\circ\sigma=\chi$. These are
the hypotheses of `restrict`. For every $n\ge 0$, the lemma
`restrict_pow_apply` shows by induction that the restricted power
agrees with the ambient power after inclusion. Write $j$ for inclusion and
$p$ for the projector with codomain restricted to the eigenspace. Then
$p j=1$, so the restricted power equals $p F^n j$. The proof of
`trace_restrict_pow` uses `LinearMap.trace_comp_comm'` to replace the trace
of that map by the trace of $F^n j p$ on the ambient space. Expanding $j p$
as the character average and distributing the linear trace gives the claimed
formula. No commutation of $F$ with each individual group operator is needed.
