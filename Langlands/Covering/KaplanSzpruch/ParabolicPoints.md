# Contraction and roots in the rational radical

These are the algebraic inputs to the canonical lifting assertion of `LocalSplittingsStatement`, corresponding to the parabolic case of Mœglin–Waldspurger, Appendix I, Proposition (a), and the uniqueness comparison there. See `LocalSplittings.md` for the source details.

`IsParabolicPair.dynamic` uses `parabolicDynamic` and `range_comp_radical_eq_unipotent_of_reductive` on the given inclusions, then evaluates the subgroup functor equalities at the identity of the base. This identifies both literal rational point images with their dynamic counterparts.

`IsParabolicPair.contraction` evaluates the cocharacter at a nonzero scalar whose powers tend to zero. `tendsto_cocharPoint_pow_conj` gives joint convergence of power conjugation to the identity near each radical point. The limit of a parabolic point under the algebraic cocharacter belongs to the centralizer, hence commutes with the chosen element. Multiplying the original point by the inverse limit gives a radical point. Normalization follows from `conj_mem_unipotent`.

`IsParabolicPair.pow_surjective` extracts an $n$-th root when $n$ is nonzero in the field. In positive characteristic $p$, `exists_pow_eq_one_of_mem_unipotent` bounds the order of the element by divisibility into a power of $p$. An inverse exponent modulo that order gives the root. In characteristic zero, `unipotentPointPowers` supplies a root morphism on the represented unipotent radical. The proof evaluates it over the base field using `rationalCoeffEquiv`, then maps the root into the ambient group. For $n$ the kernel order, centrality and `pow_card_eq_one'` imply that any two preimages have the same $n$-th power. Applying this to the two images of a root proves `IsParabolicPair.lift_unique`.
