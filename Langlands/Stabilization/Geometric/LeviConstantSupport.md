# Convergence and support of the normalized Levi constant term

For the induction in Arthur, *A stable trace formula I*, §1, (1.7),
and the unipotent expansion of §2, pp. 30–34, take the integration data
`LeviInduction.Integration` from `LeviParabolicFactors`. Fix a source
component $i$, write $e$ for its inclusion in the full Levi inside the
ambient height group, and take a target test $f$ satisfying
`SmoothOnDomain` and `CompactSupportMod`. Denote the restriction of $f$
to the image component by $f_i$.

`Integration.kernel` is the function of $(u,k)$ in
$$
F(a)=\delta(e(a))^{1/2}\int_U\int_K
  f_i(k^{-1} e(a) u k)\,dk\,du.
$$
Here $\delta$ is the Haar modulus of Levi conjugation on the radical,
$dk$ is Haar probability, and $du$ is the given Haar measure. The input
`UnipotentRadicalCellsStatement` is used in constructing the parabolic
factors in `Integration.value`, which defines $F$.

`LeviConstantSupportStatement` asserts that a single compact set of
radical variables contains the nonzero integrand for **all** $a$ and
$k$, and the integrand is absolutely integrable for the product measure
for each $a$. The function $F$ is continuous and transforms under the
source central torus by the inverse source character. The closure of its
nonzero locus is covered by central translates of a compact set in the
source component.

The support bound comes from projecting the compact representatives of
$f$ back through the parabolic decomposition after conjugating by $K$.
The common center changes only the Levi coordinate. These assertions
concern the actual integral. Membership in a specified Levi test space
and compatibility with the relation `LeviInduction.constantTerm` would
require further results.
