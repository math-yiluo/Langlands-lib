# Diagonal and shear coordinates on the Borel

`splitBorelChart` gives a homeomorphism from the product of the
norm-one diagonal subgroup and the additive adèles to the norm-one
upper triangular subgroup of $\mathrm{GL}_2$. It sends $(z,x)$ to
$zU(x)$, where `normOneShear` is the upper unipotent homomorphism
with off-diagonal entry $x$. The chart puts the diagonal on the left
to allow integration along its left cosets.

For the inverse, `splitBorelEntry` divides the upper right entry by the
first diagonal entry, which is an idèle by `jordanBorelDiagonal`. Right
multiplication by the inverse shear then recovers the diagonal factor
`splitBorelTorus`. Entrywise calculation gives both inverse laws. The
continuity of inversion on idèles gives continuity of the recovered
shear coordinate.

`splitBorelChart_haar` transports the product of a left Haar measure on
the diagonal group and an additive Haar measure on the adèles to a left
Haar measure on the Borel, under the indicated s-finiteness and topology
hypotheses. In these coordinates left multiplication by $uU(t)$ sends
$(z,x)$ to $(uz,z_0^{-1}tz_1+x)$. Each fibre is translated after fixing
$z$, so the product measure is invariant by the fibre translation
criterion from `KPRankTwoJordanBorelHaar`.
