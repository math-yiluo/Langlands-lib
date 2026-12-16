# Normalized tame weighted orbital integrals of the unit

This is a version of the support and matching argument of Mezo, *Matching of weighted orbital integrals for metaplectic correspondences*, Corollaries 1–4 and Lemma 2, pp. 485–487, for primary Levi blocks with regular semisimple power.

Work over a nonarchimedean local field of characteristic zero with a primitive $n$th root of unity. Assume the degree is prime to the residue characteristic, the rank exceeds one, Mezo's Assumption 1 holds and the cover splits over the integral subgroup $K$. In particular the degree is odd. An `IsLeviWeight` is left Levi invariant, right $K$ invariant and vanishes on the proper coarser Levi subgroups given by nontrivial bipartitions of the blocks.

For $x$ in the Levi, `weightedUnit` evaluates the indicator of $K$ at a conjugate, multiplied by the weight of the conjugator and the Weyl factor. `weightedCoveredUnit` uses the covered unit at the star of the conjugate and the Weyl factor of $x^n$. For primary blocks and regular semisimple $x^n$, `tame_weighted_unit` gives absolute convergence and the identity

$$
\sum_b \int_{G_{x^n}\backslash G} \mathrm{weightedUnit}(b x,w,y)\,d\nu(y)
=\int_{G_{x^n}\backslash G} \mathrm{weightedCoveredUnit}(x,w,y)\,d\nu(y).
$$

The tuple $b$ consists of block scalars in $\mu_n$ with one fixed coordinate equal to one. Both sides use the same measure, which can be any measure finite on compact sets.

If a conjugate of the power is integral, first obtain an integral conjugate of the original element. Iwasawa decomposition and projection to the Levi give an integral representative under Levi conjugation. Apply torsion alignment and the Weyl factor identity to that representative, then transport the pointwise equality back by left invariance. If no such conjugate of the power exists, both sides vanish pointwise. Thus `exists_normalized_translate` selects one tuple working for all weights and conjugators, with every other term zero. The centralizers of the translates agree with that of the power. Right invariance gives continuity of the weight on the quotient, and compact support of the unit on the regular orbit gives integrability. The sum now reduces to the selected term.
