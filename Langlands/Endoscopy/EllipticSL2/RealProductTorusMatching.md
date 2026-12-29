# Matching independent sums on the ordinary torus

This is a consequence of `testTransfer_regular`, `transfer_distribution` and
`torusExpansion_interpolates` in the real elliptic $\mathrm{SL}_2$ model.
It compares finite complex linear combinations of pure products. The two
combinations may have different lengths, real tests, finite Schwartz–Bruhat
tests and coefficients.

Let $r$ select distinct real places, with nonsquare local radicands. With
real group Haar measures $\mu_i$, torus measures $dt_i$ and parameters
$\lambda_i=\mathrm{realLambda}(a_i)$ and $t_i$, `groupRows` evaluates the
product of the regular real transfer sums multiplied by the finite test.
The index is a rational norm-one point with nonzero imaginary coordinate and
finite coordinates in $W$. `RegularAgreement` equates the combined row
function with the corresponding torus evaluation function. The real
transfer `torusPair` preserves the finite test. Its pushforward of any
group combination satisfies this agreement by the regular formula in
each real coordinate.

For a central tuple $z_j$, sign pattern $e$ and finite local point $w$,
`CalibratedOrbits` requires

$$
p_{j,e}(w)=
\left(\sum_{\pi(k)=j} c_k(w)\right)
\prod_i \frac{\operatorname{sign}(e_i) F_i}
                  {\operatorname{scale}(A_{j,i,e_i})},
\qquad F_i=\mathrm{Cone.factor}(\mu_i,dt_i,\lambda_i,t_i).
$$

Here $A$ gives the Jordan measures, and each $p_{j,e}$ and $c_k$ is a
finite complex point mass distribution. The equation allows repetitions
in the central tuples and any finite map $\pi$. `calibratedOrbits_iff`
identifies each $p_{j,e}$ with a scalar multiple of the collected masses
by pointwise equality. Thus every $c$ determines exactly one $p$, even
when the finite local row set is empty. In `sourceExpansion_eq_transferred`, applying
`finiteDistribution_smul` and `finiteDistribution_gather` then gives the
weights required by `transfer_distribution`. The regular part follows
from `groupRows_eq`. This identity for the explicit transfer holds for
arbitrary $W$.

For nonempty real index set, nonsquare global radicand and open $W$,
`regularAgreement_iff_expansions` fixes any such calibrated singular terms.
Regular agreement is equivalent to equality on all expansions obtained by
varying the common finitely supported regular coefficients $b$. Indeed,
`torusExpansion_of_regularAgreement` applies finite interpolation to replace
the independent torus combination by the pushforward under `torusPair`.
This step works for arbitrary projected points. The direct comparison
then supplies the source value. Conversely, subtract the equality for
$b=0$ from the equality for a single point of mass one to recover that row.
These ordinary formulas require neither a global Hecke character nor
rational lifts of the central tuples. They make no assertion that a given
adelic orbital integral has one of these expansions.
