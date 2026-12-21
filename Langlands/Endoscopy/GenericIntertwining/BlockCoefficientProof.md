# The GL local coefficient for a block permutation

`BlockModels.chamberCoefficient` proves `BlockModels.ChamberCoefficient` for
irreducible tempered blocks over a finite extension of $\mathbb Q_p$. The
local coefficient multiplies the **target** functional. This is the
convention of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §2.1, p. 36. The two-block factor comes from the proof
of Lemma 2.2.1 on p. 39, and the factorization follows §2.3, p. 41
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
The result here concerns unnormalized integrals in a chamber. It does
not require the permutation to stabilize the inducing representation.

Let $T_w$ be `tensorReindex` for the block permutation $w$. Use the given
Jacquet families for $\omega$ and $\omega\circ T_w^{-1}$, and write their
evaluations on induced vectors via `source` as $\Omega_s$ and $\Omega'_{ws}$.
For each presentation $X$, the theorem gives a real $b$ such that whenever
$\Re(s_i-s_j)>b$ for every inversion $(i,j)$ of $w$, every integral $J$
satisfying `IsIntertwiningIntegral` obeys
\[
  \left(\prod_{(i,j)\in\operatorname{Inv}(w)}\gamma_{ij}(s_i-s_j)\right)
  \Omega'_{ws}(Jf)=\Omega_s(f)
\]
for every $f$. Here `pairGamma` takes the epsilon monomial and the
$L$-polynomial of $\pi_i\times\pi_j^\vee$ from `X.e` and `X.L`, and the
$L$-polynomial of $\pi_i^\vee\times\pi_j$ from `X.D`. Its value at $t$ is
\[
  \epsilon(t,\pi_i\times\pi_j^\vee,\psi)
  \frac{L(1-t,\pi_i^\vee\times\pi_j)}{L(t,\pi_i\times\pi_j^\vee)}.
\]
The signed representatives and the products of the same self-dual scalar
Haar measure are used throughout the Jacquet and intertwining integrals.

## Proof

Apply `BlockLine.JacquetSliceStatement.chamberCoefficient` to
`BlockLine.jacquetSliceStatement.{u,v}`, `BlockModels.jacquetExistence.{u,max u v}`,
and the signed two-block formula `twoBlockCoefficient.{u,v}` from
`TwoBlockCoefficientProof`. The universe arguments of `jacquetExistence`
match `Blocks.{u,max u v}` in the chamber statement.

For an adjacent exchange $j=i+1$, the slice comparison gives a nonzero
Whittaker form on the pair. Jacquet existence supplies families for this
form and its transport to the exchanged pair. At $(s_i,s_j)$ sufficiently
far in the pair chamber, `realized_pair` supplies a pair integral satisfying
the two-block equation. For any given ambient integral $J$,
`targetSlices_of_integrals` identifies the pair integral applied to each
contracted source slice as a target slice of $Jf$. The contraction removes
the outer half modulus and compares the target values after undoing both
tensor permutations. Multiply the target slices and $Jf$ by the single
factor $\gamma_{ij}(s_i-s_j)$. The pair equation now gives equality of
Jacquet evaluations at every ambient group element, so
`SliceDescent.integralComparison` gives the full equation without division.

`HasCoefficient.of_adjacent` inducts on the number of inversions. For the
identity the tensor transport is trivial, `JacquetFamily.unique` identifies
the two families, the integral is the identity and the product is empty.
For $w\ne 1$, choose an adjacent right descent $\sigma$ and set
$\tau=w\sigma$. Then $w=\tau\sigma$ with additive lengths. The intermediate
form $\omega\circ T_\sigma^{-1}$ is nonzero and generic, so Jacquet
existence provides one family shared by both steps. `permutedDual_mul`
identifies the final form with $\omega\circ T_w^{-1}$.

The inversions split disjointly into those of $\sigma$ and those of $\tau$
pulled back on both indices by $\sigma^{-1}$. This splits the product and
carries the chamber inequalities to the two steps. `IntegralComparison.mul`
takes the maximum of the two coefficient bounds and the two integral
existence bounds. In this chamber `integralCocycle` identifies the given
$J$ with the composite of the two chosen integrals. Apply the second
equation to the output of the first integral, then apply the first equation.
The induction works with the scalar tables directly, so the last step can
use exactly `X.L`, `X.D`, `X.e` and their certificates for the given $X$.
