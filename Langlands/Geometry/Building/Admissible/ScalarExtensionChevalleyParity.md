# Values at the Chevalley origin on Galois-fixed root points

Fix a Galois-compatible pinning over `ℓ` and a subgroup `H` of the `k`-automorphisms of `ℓ`
that acts trivially on the characters of the base-changed torus. Suppose that the
additive order of each nonzero `H`-fixed scalar lies in a set `Z`.
`ChevalleyOrigin.origin_val_mem` proves that the value at the Chevalley origin of every
nonidentity `H`-fixed point of a root group belongs to `Z`. The split apartment and
its centralizer compatibility are supplied. For example, when the nonzero fixed
scalars have even order, the root values in the conclusion are even.

For a simple root the root map is injective, and Galois compatibility gives the
coefficient action of `H` on its image because `H` fixes the root. A nonidentity
fixed point thus has a nonzero fixed coefficient. The product of the opposite factors
with the root point of coefficient `1` also belongs to the fixed subgroup, by
uniqueness of the opposite factors. The rank-one product acts by the corresponding
simple reflection and fixes the origin because the coefficient `1` has order zero.
The general conclusion follows from `KPApartmentData.val_mem_of_simple`.

The calculation combines the opposite factorization and valuation-zero reflections
of Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Propositions 2.11.17
and 6.2.1, with the compatible simple-root maps and Chevalley valuations of
Construction 6.1.21 and §7.9.2. The order constraint is the part of the calculation
used to control the effect of further ramification on special points, as in §7.11.
