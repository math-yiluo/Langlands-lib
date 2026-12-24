# The relative Weil pairing on a quadratic norm-one torus

This gives an algebraic construction of the pairing used in the base change
calculation of Langlands and Shelstad, *On the definition of transfer
factors*, §1.1, p. 4, and in the term of §3.5. Use the crossed product in
[EndoscopicSL2Weil](EndoscopicSL2Weil.md). Let $E=F(\sqrt d)$ be quadratic
in characteristic zero. Assume `LocalClasses d` and choose $u\in F^\times$
outside the norm group. Write $W$ for `Relative d u`, $i$ for `unitLift`
and $j$ for `flipLift`. Parity acts through `latticeSign` on the lattice
$\mathbb Z$. The dual group is $\operatorname{Hom}(\mathbb Z,\mathbb C^\times)$.

For a dual cocycle $c$, `kernelCharacter` is the character
$k(x)=c(i(x))(1)$ of $E^\times$. Indeed, $i(x)$ acts trivially on the dual,
while $j$ acts by inversion. Comparing the two evaluations of the cocycle on
$j i(x)=i(\bar x)j$ gives $k(\bar x)=k(x)^{-1}$. Hence $k$ kills all
scalar norms. Evaluating on $j^2=i(u)$ gives $k(u)=1$. Since the norm
quotient has order two, `kernelCharacter_scalar` follows for all scalars.

The map $x\mapsto x/\bar x$ is onto the norm-one torus and has scalar
kernel by `hilbertMap_surjective` and `hilbertMap_eq_one_iff`.
`relativePair_apply` descends $k$ through this map, proving

$$
\operatorname{relativePair}(c)(x/\bar x)=c(i(x))(1).
$$

`relativePair` is defined on all cochains as required by `IsTorusPairing`.
The fallback for a restriction that fails to descend is the trivial
character. The proof excludes this case for every cocycle under the stated
hypotheses. Surjectivity gives multiplicativity in cocycles and triviality
on coboundaries by checking on the Weil kernel.

`relativePair_choice` transports the pairing law to a classical `SL2.Choice`
whose action agrees with parity. When the lift is $i$ and the pairing is
`relativePair`, `relativePair_baseChange` proves `SL2.BaseChange` in this
model. These results concern the algebraic pairing. They impose no
continuity on the cocycles and do not construct the other data of a
classical choice.
