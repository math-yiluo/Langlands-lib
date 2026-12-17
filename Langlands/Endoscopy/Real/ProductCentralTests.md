# Periodicity and the necessary central character at finite places

For the [central tests of the constituent prescriptions](ProductGlobalization.md),
this module computes the finite contribution required on the diagonal
subgroups. The input is the character condition motivated by Arthur §6.2,
pp. 310–311 and Remark 2 on p. 319. The results below follow from that
condition and the particular scaling convention of `ProductGlobalization`.
They address common scales in the argument of AGIKMS, Appendix E.3,
pp. 197–199.

## Full test groups

At row $i$ let $Z_i$ be the finite subgroup of tuples in `CentralTests`,
$k_i$ the initial doubled weight and $m_i$ the base doubled weight. At
scale $n$ define `CentralTests.required` on $Z_i$ by
\[
 z\longmapsto \left(z_u^{\lfloor k_i/2\rfloor}
 \prod_{v\ne u}z_v^{\lfloor n m_i/2\rfloor}\right)^{-1}.
\]
This is a homomorphism by commutativity. `balanced_iff` says that the
family of finite characters must equal this family, and conversely that
equality gives `Balanced`. The operation `corrected` replaces exactly the
finite character field by this prescription. `balanced_corrected` verifies
the identity at the chosen scale.

Put $M=\prod_i |Z_i|$, called `CentralTests.modulus`. The product is
positive. Each coordinate of each tuple has order dividing $M$, as it is
the image of an element whose order divides $|Z_i|$. Replacing $n$ by
$n+2q$ for $M\mid q$ adds $qm_i$ to the exponent at each auxiliary place,
leaving every value unchanged. This proves `required_period` and
`balanced_period`, including for the trivial rows.

## The diagonal minus one

There is a symplectic plane by the shape hypothesis. Its scaled weight is
odd by admissibility, so `Admissible.odd` gives odd $n$. Now take an
orthogonal plane. Its base weight is even. The prescribed finite character
on the tuple $(-1,\ldots,-1)$ must have value
\[
 (-1)^{k_i/2 + A m_i/2}, \qquad A=\#\{v\mid\infty:v\ne u\}.
\]
Indeed $n m_i/2=n(m_i/2)$ and $(-1)^n=-1$. This proves
`Admissible.finite_minusOne` independently of the size of $n$.

If the finite part is spherical, `Balanced.spherical_minusOne` first gives
even $k_i/2+A(nm_i/2)$ before removing the scale. With `CommonScales` and
auxiliary counts $A$ and $A+1$, the two parity conditions imply even
$nm_i/2$, hence even $k_i/2$, and then even $m_i/2$ by oddness of $n$.
This is `CommonScales.spherical_even`. Consecutive degrees of totally real
fields give precisely these counts by `card_away`.

These are restrictions on the characters on the **given** test groups.
The minus-one condition alone does not test other elements. The formal
replacement in `corrected` supplies neither an extension to local finite
characters nor an automorphic realization. In particular one must still
check compatibility with the finite-place bound of the globalization.
