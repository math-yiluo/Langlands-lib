# From stable coefficients to elliptic transfer

`EllipticTransferStatement` is a step toward the comparison on the symmetric
Hecke algebra in Arthur, *The Endoscopic Classification of Representations*,
Theorem 1.5.2 and (1.5.3)–(1.5.5), pp. 45–46, and Mok, *Endoscopic
Classification of Representations of Quasi-Split Unitary Groups*,
Theorem 2.5.2 and (2.5.1)–(2.5.8), pp. 34–35. It is an internal implication
combining `EllipticSupportStatement` with a regrouping of each stable row of
`LocalPacket.StableAt`.

At a fixed level, radius and ambient class $c$, keep a finite set of data
covering the active data. For each datum, `StableLabels` indexes the
parameters in its stable expansion, labels them by its own classes, and
identifies the lifts of `EllipticOrbits` over this datum with **all** indices
whose labels transfer to $c$. Labels need not be distinct. The orbit data
already identify the orbits with copies paired with ambient components,
and specify the stabilizer orders and the weights. The ambient component
group has exponent dividing two.

On the separated symmetric tests of `LocalAssembly`, with their specified
finite Schwartz–Bruhat representatives, require a matching test for each
active datum and zero for any further datum in the set. The associated
stable row must be the pushforward of a finitely supported coefficient
function on its indices. For a lift $a$ over the datum $e$ let
$x=s_0+\operatorname{element}(e,a)$. Its coefficient must be
$$
 \operatorname{parts}(e,a)^{-1}\,\eta_a\prod_{i\in V} v_{a,i},
 \qquad V=\operatorname{slicePlaces}(S).
$$
Here $v_{a,i}$ is the local character sum from `LocalModels.values`, paired
at the localization of $x$, multiplied by a scalar $b_{a,i}$. The
normalization condition is $\eta_a\prod_{i\in V} b_{a,i}=\epsilon(x)$.
Only the coefficients above $c$ must satisfy these product identities.

For the class and radius of an elliptic parameter, the lower-rank
hypotheses, separation, rigidity and the rule on selected inducing spaces
allow `EllipticSupportStatement` to exclude proper Levi contributions.
The same regrouping also applies if the selected proper inducing spaces
at this level are already empty, without requiring ellipticity.
Summing the coefficients then yields `LocalPacket.EllipticAt`, including a
single family of matching tests. This implication leaves the parameter
indexing, stable coefficients, normalizations and local identities as
inputs. It does not identify individual representatives of an outer orbit.
