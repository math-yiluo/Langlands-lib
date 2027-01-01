# Comparing the two continuations on a fixed block

For a pair of charts let $I$ and $J$ denote their injections `pack` from the full fixed blocks into the compact pictures. Let $N$ and $d$ be the compact numerator and denominator pulled back along the common height lift. For a supplied fraction $A$ continuing the standard integral, `edge_fraction` proves that a single nonzero scalar $a$ satisfies
$$
N(z) I(v)=d(z)\,a\, J(A(z)v)
$$
wherever the denominator of $A$ is nonzero. The compact denominator is allowed to vanish there.

The integral comparison extends the arguments of `IntertwiningMeasure` and `IntertwiningBlock` to a source cocharacter with the same centralizer as the reference cocharacter. The two quotient measures differ by a constant under the identification of radicals. Transporting a smooth dual functional through the Levi isomorphism and twist and comparing on quotient representatives gives `edge_measure` with that constant. The continued operator preserves level invariance. Thus each image has a preimage in the target block, and restriction to the compact picture computes its packed value. On the starting region agreement with the integral and zero height on the compact subgroup give the prescribed weak integral up to the measure factor.

Use a linear left inverse of $J$ on the compact picture, divide by $d$ on the starting region and multiply by the measure factor to obtain a continuous linear map on the finite dimensional source. It is a standard integral there. Its packed comparison uses the reciprocal of that factor. This proves `edge_integral`.

The inverse image of the starting region is open and nonempty. It therefore lies in the interior of the integral domain and meets the nonvanishing locus of the denominator of $A$. Integral uniqueness identifies both maps on this open intersection. After clearing the denominator of $A$, each side has finite Laurent expansion on every vector. Indeed, regular unramified functions pull back along the lift to finite sums of height monomials. Apply `FiniteExpansion.eq_of_eventually` and cancel the denominator of $A$ wherever it is nonzero.
