# Finiteness of central values from transport equations

Fix a parabolic pair $P=MN$ in $G$ over a field $F$, an automorphism
$θ$ of $G$ of finite geometric outer order and a point $x$ of $\mathbb G_m(F)$.
For a subgroup $U$ of $M(F)$ and a set $B$ of automorphisms of $M$,
`FixedKernel U x B` says that the only value in $U$ of a central
cocharacter at $x$ that is fixed **as a cocharacter** by all of $B$ is the
identity. More precisely, if $βν=ν$ for all $β\in B$ and $ν(x)\in U$,
then $ν(x)=1$.

This condition isolates the counting step of `Generation.PrimitiveFiniteness`.
The intended $U$ is the kernel of the ambient twisted height on $M(F)$.
The intended $B$ consists of symmetries of discrete inducing data, including
transports by twisted conjugation. Verifying the condition for such data is
a separate representation-theoretic question.

## Character comparison

`finite_central_values` takes a family of characters $ξ_i:M(F)\to\mathbb C^×$
and two fixed functions $c,ω:M(F)\to\mathbb C^×$. For each $i$, let $B_i$
be a set of automorphisms satisfying `Transport A θ`, mapping $U$ into $U$,
and satisfying `FixedKernel U x` as a set. At each central point $m$ and
for each $β\in B_i$ assume
\[
 (cξ_i)(βm)=(cξ_i)(m)\quad\text{or}\quad
 (cξ_i)(βm)=ω(m)(cξ_i)(m).
\]
These are the alternatives arising from ordinary and twisted equivalence
on a central scalar. The theorem concludes that for every central
cocharacter $χ$ with $χ(x)\in U$ the set of values $ξ_i(χ(x))$ is finite.

## Proof

Choose the finite stable set $S$ containing $χ$ from `finiteTransport`.
Record for each ordered pair $p,q\in S$ and each of the two alternatives
whether the equation holds with $m=p(x)$ and $βm$ replaced by $q(x)$.
There are finitely many possible tables. Suppose that $i,j$ have the same
table and put $ψ=ξ_i/ξ_j$ and $z=ψ(χ(x))$. The subset $V$ of $S$ on
which $p(x)\in U$ and $ψ(p(x))=z$ contains $χ$. Each $β\in B_i$ maps
$V$ into itself. Indeed, with $q=βp$ the same alternative holds for both
indices and division cancels the two fixed factors. Since $β$ is invertible
and $V$ is finite, $β$ permutes $V$.

In `fixed_power` factor every cocharacter in $V$ through a split component
of $M$ and add the lifts in its cocharacter lattice. The resulting central
cocharacter of $M$ is fixed by every $β\in B_i$ because of this permutation.
Its value at $x$ is in $U$, so `FixedKernel` makes the value the identity.
Applying $ψ$ gives $z^{|V|}=1$. The exponent lies between $1$ and $|S|$.
For each realized table one can now choose a reference index $j$. All
values at that table have a power of order in this bounded interval equal
to the corresponding power at $j$. Each such equation has finitely many
solutions by `Polynomial.nthRootsFinset`. Taking the finite unions proves
the result, including the case of an empty family.
