# The sign near split torsion elements

`KPTorsionStarSignStatement`, proved by `kpTorsionStarSign`, concerns a nonarchimedean local field of characteristic zero containing a primitive root of unity of positive even order $n$. In positive rank, for each $s$ with $s^n=1$ there is a sign constant on the elements near $s$ whose $n$th power is regular semisimple. The sign here is `kpStarSign`. No regularity of $s$ is required.

This local consequence of the scalar and Levi formulas supplies the sign needed for transfer near the identity. On a block with scalar torsion part, the perturbation near one has square determinant by openness of squaring. Its sign is one by `kpSmallStarSign` when its power is regular. The scalar law therefore leaves a fixed sign, and the square determinants drop out of all cross terms in the Levi formula as well.

The polynomial $X^n-1$ splits with simple roots. Conjugate $s$ to block scalar form with distinct scalars, so that commuting perturbations lie in this Levi. The semisimple slice lemma `kpEventuallyOfSlice` then extends the assertion from commuting perturbations to a neighborhood using conjugation invariance of the sign and of regularity of the power.
