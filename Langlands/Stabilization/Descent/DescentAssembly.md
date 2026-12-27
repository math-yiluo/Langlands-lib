# From the local expressions to the sum over rational classes

`DescentAssemblyStatement` formalizes the passage from the sum of the right
sides of VII.5.9(2) to the right side of VII.8.1(1) of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, pp. 833 and 916–917.
The factor $|W^G(\mu)|^{-1}|\operatorname{Fix}^G(\mu,\omega_{\bar G})|^{-1}$
is omitted on both sides. The equality can be multiplied by that scalar
without a nonvanishing condition.

The index `h` runs over the supplied finite endoscopic family. Its local
relevance sets are `A h`. `Profiles h` consists of the tuples of local
double classes at $V$ satisfying these tests. For each tuple, `Lift` selects
the corresponding representatives in a single set `R` for the global
double classes unramified away from $V$. `Indices d` uses the relevance
tests **at all places** for the rational representative $d$.

An `Occurrence` supplies a quasi-split inner index of a geometric coefficient
system and a point representing the identity. `unipotent` uses the recursive
`GeometricCoefficients.System.Parameters.SA` at its parameter and evaluates
through the chosen linear lift of stable tests, as in
`CentralizerData.stableUnipotent`. No ambient conjugacy class lifting the
endoscopic index is required. `factor` is $\tau(\bar H)^{-1}|W^{\bar H}|$.
The occurrence, its measure normalization and the Weyl group order are
inputs. Independence of the linear lift requires the separate stability
result.

`localSum` sums the transfer classes of VII.7.16(1) evaluated by this form
with the factors $C$, $c[d_V]$ and `factor`. `rationalSum` has the form

$$
\sum_d m(d) |U[W,d]|^{-1}\sum_a \omega(s(W,d,a)b(W,d)) X(W,d,a),
$$

where `m.mass` uses the Tamagawa number, rational component index and
measured lattice covolume. `X` sums `factor` times the unipotent evaluation
of each auxiliary transferred test over `Indices d`. The auxiliary groups,
adelic representatives, character and masses are common to all endoscopic
indices. `Comparisons` requires the first evaluation, the volume ratio,
the local component factor and eventual agreement with that character.

The statement takes `DescentRepresentativesStatement` and
`DescentUniformStatement` as premises. It uses the finite conjugacy cover and
finite component index for existence of `R`, and VII.5.5(4) on the prescribed
unramified representatives for the change in the relevance tests. It works
for every such `R` and permits empty local or rational fibres. Identifying
the endoscopic family and the two expressions with the original geometric
distributions, including the input of VII.5.6 when there is no relevant
local tuple, lies outside this equality of sums.
