# Restriction of scalars on the inducing Levi

`CyclicInductionLeviStatement` identifies the restriction of scalars of
an element of a two-block Levi subgroup of `GL_{r_H+1}(E)` with the Levi
embedding, in `GL_{r_G+1}(F)`, of the two restricted blocks. The block
sizes satisfy `m_G(i) + 1 = (m_H(i) + 1) d` and the ranks satisfy
`r_G + 1 = (r_H + 1) d`, where `d` is the length of the supplied basis
of `E` over `F`. `restrictionLeviComponents` restricts each block with
this basis and reindexes it along the stated block equality; the ambient
comparison reindexes along the stated rank equality. The formula holds
at independent field universes. `cyclicInductionLevi` proves the
statement from `restrictionEmbedding_leviEmbedding`.

Each entry of a restricted matrix is an entry of the multiplication
matrix of the corresponding original entry. The index of that entry is
the sum of its position in the field basis and the extension degree
times its original row or column index. Passing through either the
inducing Levi or the ambient Levi gives the same index, because the
block sizes are multiplied by the same extension degree. The diagonal
block entries therefore agree, and the off-block entries vanish on both
sides.

The module also proves `isRegularElliptic_restrictionEmbedding`: an
element of `GL_m(E)` with `m > 0` and `d > 0` that is regular elliptic,
and whose restriction is regular semisimple, has a regular elliptic
restriction. At the elliptic element the algebra defined by its
characteristic polynomial is a field. For a factorization of the
restricted characteristic polynomial over `F`, both factors map into
this field. Their product is zero by Cayley–Hamilton, injectivity of
the restriction map and injectivity of the regular commutant evaluation.
One factor therefore vanishes on the original element, hence also on
the restricted element. By injectivity of regular evaluation on that
side it is divisible by the restricted characteristic polynomial, so
its cofactor is a unit. Positive rank excludes a unit characteristic
polynomial.

These are the algebraic block and ellipticity comparisons for the
local descent in Waldspurger, *Sur les intégrales orbitales tordues pour
les groupes linéaires* (1991), Théorèmes VIII.4–VIII.5, printed
pp. 894–895.

The restriction embedding is the one in Waldspurger II.1, printed
p. 856, and Henniart–Herb, *Automorphic induction for GL(n)* (1995),
§3.1, printed p. 139.
