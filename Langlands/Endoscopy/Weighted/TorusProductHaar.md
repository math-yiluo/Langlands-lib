# Local Haar transport from a product of tori

The central and simply connected factors in Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146
and §5.3, p. 151, carry measures related by local transport. This
module computes the effect of such a comparison on the positive
subgroup, including when the tori have ramified splitting fields.

`TorusProductHaar` takes a homomorphism
\(f:Z(F)\times W(F)\to T(F)\) and a continuous return homomorphism
whose two composites are the \(n\)-th power, with \(n\) prime to the
residue characteristic \(p\). The measures on \(Z(F)\) and \(W(F)\)
give their largest compact subgroups volume one. `MatchesHaar` asks
for a local isomorphism and compatibility of the product and target
Haar measures on one compact open subgroup. In particular it supplies
continuity of \(f\).

Both maps preserve the condition \(x^{p^i}\to1\). On each positive
subgroup the \(n\)-th power is bijective by the pro-\(p\) power theorem.
Applying the return map proves injectivity of \(f\) on the product of
the positive subgroups. Taking an \(n\)-th root on the target and then
applying the return map proves surjectivity there.

Consequently `MatchesHaar.image_eq` applies on this whole compact
open product. The relative index formula gives the positive mass
of each factor as the reciprocal of its compact order. Multiplying
the two masses proves `TorusProductHaar.positive_mass`
\[
 d t(T^+)=\frac{1}{c(Z)c(W)}.
\]
The local measure comparison and the prime-to-\(p\) power condition
are explicit inputs.
