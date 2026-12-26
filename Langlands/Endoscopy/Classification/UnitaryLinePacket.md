# Parameters and packet characters of the unitary line

These are consequences of the parameter and packet conventions of
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets*, arXiv:2410.13504v3, §§1.2, 1.5–1.6. The Weil group
and its quadratic character are variables. The construction uses the
nonarchimedean parameter convention.

`Index.trivialUnitaryLine` gives an explicit parameter of the norm-one torus.
The constant identity homomorphism has semisimple Weil action with compact
image and constant polynomial entries on the special linear factors. The
identity matrix defines a nondegenerate symmetric form giving conjugate
parity $+1$.

For **every** parameter of this group, `Index.unitaryLine_swap` proves
temperedness, equality of the swapped and original classes, and
co-temperedness. By Mathlib's `Matrix.SL2.commutator_eq_top`, every element
of $\mathrm{SL}_2(\mathbb C)$ belongs to its commutator subgroup. On a line
the determinant is the only matrix entry and the determinant character
kills the commutator subgroup. Applying `Index.trivial_on_line` separately
to the two factors leaves only the Weil action, which can be nontrivial.

The packet calculation works for any key of standard degree one in a
`PacketTable`. Every block contributes a positive integral dimension.
Removing one block leaves a multiset of dimension zero, hence the empty
multiset. The single-block lemma excludes a bad pair and gives exactly one
good occurrence. Every sign vector on that singleton is zero or the central
vector. Consequently `PacketTable.one_central` sends every representative
to zero in the component quotient.

`PacketTable.one_character` **assumes** `PairingBijection`. Surjectivity
produces a packet occurrence paired with the trivial character. Injectivity
and the quotient calculation force every occurrence to equal it. The point
index is one in standard degree one. Thus for every representative and
every test the point distribution is the character of the unique entry.
The argument does not construct the packet table or prove pairing
bijectivity from the parameter alone.
