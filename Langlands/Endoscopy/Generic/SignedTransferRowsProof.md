# The signed twisted matching sum and its codimension factor

`signedTransferRows` gives the matrix algebra the entrywise norm, using `UltrametricMatrix.norm_mul_le` for submultiplicativity. The fixed group is closed by continuity of the twist and `mem_groupOf_iff_fixed`. `signedTrace` supplies the involutive product reversal and the identity between the adjoint on units and the inverse twist. Hence every isometry belongs to the group. The kernel defining `signedFixed` gives skewness. Conjugation commutes with base field scalars. The ambient Haar measure is right invariant by general linear unimodularity and inversion invariant by regularity and right invariance. These facts allow `fiberClassRows` to be used with common scalar $s^{-1}$.

For an orbital term at $x$, the point $t^{-2}x$ has the same stabilizer, since the action commutes with scalar multiplication. `rebase` substitutes the subgroup equality, keeping the measurable structure, compatible measure and normalization on the quotient. The orbit function for $\varphi$ at the new point is exactly the old one for `scalarDilation (t ^ 2) φ`, so both integrability and the integral transport. `orbit_iff` gives the corresponding equivalence for orbit membership.

Let $A$ denote a row returned by `fiberClassRows` at index $\gamma$.
Write $\rho=|t|_F$ for the Haar modulus `dilationRadius t`, viewed in
$\mathbb C$. The lemma `row` moves the points as above and divides each
weight by $\rho^d$, giving a row $R$. For the representative $y$ of a
term, the resulting weight is

$$
\frac{1}{\rho^d}\frac{s^{-1}T.\mathrm{factor}(\gamma,y)}{\delta}
=\frac{T.\mathrm{factor}(\gamma,y)}{\delta\,s\,\rho^d}.
$$

The scalar multiplying `scalarDilation (t ^ 2) φ` in `regularDilation`
is $\rho^d/(\rho^2)^{\dim_F X}$. Since $\dim_F X=d+r$, this equals
$\rho^{-d}\rho^{-2r}$. The first factor is already in the new weights,
so the termwise integral identities give

$$A(\operatorname{regularDilation}(d,t,\varphi))=|t|_F^{-2r}R(\varphi).$$

At each index and scale the proof keeps the injection from the terms of
$A$ to the representatives. Thus its image still consists exactly of
the classes meeting the chart on $U$. For $t^2 v\in U$, `orbit_iff`
transports the unique orbit membership criterion for the norm relation
at $t^2 v$ to the new row at $v$.

For a fixed test function, `GermDilation.small` puts the dilated support
inside $U$ for all sufficiently large $\ell$ along $t_\ell\to 0$.
This bound is independent of $\gamma$, so the equality from
`fiberClassRows` applies simultaneously at every index. Multiplying by
$s$ cancels the normalization $s^{-1}$ and gives `Matches` with row
multiplier $s|t_\ell|_F^{-2r}$.
