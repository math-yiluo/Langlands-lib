# The adelic intertwining integral for a swap of two blocks

Let \(P\) and \(Q\) be the upper block parabolics of \(\mathrm{GL}_n\)
with block sizes \((a,b)\) and \((b,a)\), respectively. Write \(U\)
and \(V\) for their radicals and let \(w\) move the first block of
the source to the second block of the target and the second block
of the source to the first block of the target.

The general intertwining integral of Mœglin and Waldspurger,
*Spectral decomposition and Eisenstein series* (1995), II.1.6,
integrates \(\phi_\lambda(w^{-1}vg)\) over the left quotient of
\(V(\mathbb A_F)\) by the rational stabilizer. This module derives
the two-block specialization of that integral. It is the block
exchange used by the unnormalized intertwining operator in
Mœglin and Waldspurger, *Le spectre résiduel de GL(n)* (1989),
§I.1, p. 607.

In Lean the radicals have explicit subgroup-functor ranges.
`blockSwapPoint` uses the inverse of `Langlands.Automorphic.blockSwap`
to pass from the source numbering to the target numbering.
`twoBlockWeight_blockSwap_inv` checks the resulting complementary
weights on the two summands of the index set.
`intertwiningRationalSubgroup_blockSwap_eq_bot` uses
`pointsEquiv_constantPoint_permPoint` and
`permGL_symm_conj_mem_blockUnipotentSubgroup_iff` to express both
membership conditions in the target matrix coordinates. For each
pair of indices, one of the opposite weight inequalities holds.
The corresponding condition fixes the entry to that of the identity.

`intertwiningIntegral_blockSwap` identifies the quotient projection
with a measurable bijection. The entire radical is a fundamental
domain, so the quotient measure is the pushforward of the Haar
measure normalized by \(\operatorname{vol}(V(F)\backslash
V(\mathbb A_F))=1\). Pulling back the Bochner integral gives
\(\int_{V(\mathbb A_F)}\phi_\lambda(w^{-1}vg)\,dv\), with the same
normalization.
