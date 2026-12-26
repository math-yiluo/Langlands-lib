# A relative character independent of the target face

For closed subgroups $R,F$ of a locally compact group and $M\le R\cap F$,
`relativeCharacter` on $M$ is the complex character
$\delta_R/\delta_{R\cap F}$ of the two conjugation moduli. In the
nonarchimedean case it is positive with open kernel. The lemmas
`IsPositiveSmooth.mul` and `.div` use the intersection of the two open
kernels to show that the class of such characters is closed under products
and quotients.

Suppose the group is second countable and $R=L\ltimes U$ is a closed
semidirect decomposition with continuous projection, $M\le L\le F$.
Then `relativeCharacter_radical` proves

$$
\frac{\delta_R(m)}{\delta_{R\cap F}(m)}=
\frac{\delta_U(m)}{\delta_{U\cap F}(m)}.
$$

The projection preserves $F$ on the intersection because it lands in $L$.
Thus `interOfProjection` gives $R\cap F=L\ltimes(U\cap F)$ with continuous
projection. Apply the semidirect product theorem for Haar characters to
both groups and cancel $\delta_L(m)$.

For a stable cell write $F=wQw^{-1}$. The refinement tests give
$U_s\le R\le P_s$ and $M_s\cap R\le F$. Restricting the target decomposition
to $R$ gives the preceding situation with $L=M_s\cap R$. The target Levi
is closed by continuity of its projection. `CellData.Refines.ratio_eq_relative`
combines the cancellation with `StableCell.ratio_eq_ambient`. On any
$M\le M_s\cap R$ this expresses the factor in terms of $R,F$ alone.
This is an internal comparison for repeated cells in the geometric
filtration used with the AGIKMS Appendix B terminal complex.
