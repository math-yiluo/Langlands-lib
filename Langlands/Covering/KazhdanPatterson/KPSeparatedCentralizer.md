# Centralizers for separated powers

Let $x$ be a Levi element with primary blocks over a characteristic zero
field containing a primitive $n$th root of unity, with $n>0$. Assume Mezo's
Assumption 1 and that the centralizer of the semisimple part of $x^n$ in the
ambient general linear group lies in the Levi (`Separated`).

For every tuple $a$ of $n$th roots of unity acting by block scalars,
`Separated.centralizer_translate` gives

$$Z_G(x^n)=Z_G(ax).$$

`Separated.semisimpleCentralizer_translate` proves the same equality for the
semisimple parts. Thus all the linear conjugacy orbits in the comparison can
use the same space of conjugators modulo the stabilizer, including when a
block has nontrivial unipotent part.

The rectangular matrix `kpBlockColumn` includes a block into the ambient
coordinate space. It intertwines the block and the embedded matrix. By
uniqueness of the Jordan decomposition, the matrix semisimple part corresponds
to the linear semisimple part. The intertwining theorem of
`LinearAlgebra.JordanChevalleyFunctoriality` then applies to each block column,
proving that taking semisimple parts commutes with Levi embedding.

Every centralizing matrix commutes with the polynomial semisimple part,
so separation forces the centralizer of the power into the Levi. There
`KPPrimary.commute_of_commute_pow` applies block by block. For the
semisimple centralizer the corresponding step uses
`KPPrimaryLevi.commute_semisimple_pow_iff`. The reverse inclusions follow by
powering. Finally block scalar translation preserves primarity and the power,
so both comparisons apply to every translate.
