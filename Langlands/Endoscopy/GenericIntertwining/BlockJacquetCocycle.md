# Composition of the Whittaker-preserving block maps

Consider irreducible tempered blocks of a general linear group over a
$p$-adic field, an additive character and its self-dual Haar measure.
For a permutation $w$, take an `Operators` presentation $X$ and write
$R_w(0)$ for its normalized operator at zero. Define
$$
 A_w(\pi)=\prod_{i<j,\;w i>w j}
 \frac{L(1,\pi_i^\vee\times\pi_j)}{L(1,\pi_i\times\pi_j^\vee)},
 \qquad T_w(\pi)=A_w(\pi) R_w(0).
$$
The definitions `residual` and `jacquetValue` use reciprocal polynomials
as in `BlockProduct` and the actual induced map into the reindexed standard
model. The construction is a consequence of the normalizations and the
Whittaker comparison in AGIKMS v3 §1.7, Theorem 1.8.1 and §§2.1–2.4.
The composition assertion for the corrected maps is derived here.

`residual_ne_zero` identifies $A_w$ with the value of a product of units
from a tempered pair table. The same comparison and uniqueness of normalized
values prove `jacquetValue_unique`. For a second permutation $t$, pull the
table back along $w^{-1}$ in both arguments. At $(w i,w j)$ the new weight
is the old weight at $(i,j)$. Thus `InversionProduct.ratios_mul` gives
$A_{tw}(\pi)=A_t(w\pi)A_w(\pi)$ even when a second crossing undoes a first
one. Combining `residual_mul` with the normalized cocycle and linearity gives
$$
 T_{tw}(\pi)=T_t(w\pi)\circ T_w(\pi).
$$
`jacquetValue_bijective` uses the unitary-axis isomorphism and nonvanishing
of the multiplier.

Given a nonzero inducing Whittaker functional and the two Jacquet families
for it and its tensor reindexing, `jacquetValue_preserves` proves
$\Omega'_{0}(T_w f)=\Omega_0(f)$ with the two `source` identifications.
It specializes `chamberCoefficient` via `ChamberEquation.scaled` and moves
the scalar through both linear maps. Under ordinary rank isomorphisms or
rank isomorphisms to the reversed blocks pulled back by the pinned twist,
`PairTable.stable` or `PairTable.twisted` makes $A_w=1$. The last two
lemmas therefore recover $R_w(0)$ itself in these cases.
