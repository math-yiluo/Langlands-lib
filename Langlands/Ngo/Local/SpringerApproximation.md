# Uniform approximation with the Picard action

`Langlands.Ngo.Local.SpringerApproximationStatement` formulates Ngô,
Proposition 3.5.1, printed p. 43, for the twisted Kostant data on the
power series disc. Let $k$ be a finite field, $k_v/k$ finite and
$O_v=k_v[[t]]$. The split pinned group satisfies `GoodCharacteristic`.
The character and cocharacter lattices are finite free, the root datum
is reduced, and the root datum identification intertwines the two
actions defining the twists on the character lattice. A Kostant pair
specifies the twisted characteristic morphism and section. Write $x$
for an integral parameter whose generic point lies in the regular
semisimple base, as expressed by `GenericallyRegular`.

There is a single integer $N>1$ with the following property. For each
finite extension $k'/k$ and each parameter $d$ over $O_v\otimes_k k'$
whose restriction modulo $t^N$ equals that of $x$, the affine Springer
fibre at $d$ with the action of its local Picard group is isomorphic to
the base change to $k'$ of the corresponding pair at $x$. The precision
bound $N>1$ is a harmless strengthening of the existence of a natural
number in the proposition, since increasing $N$ only restricts the
parameters under consideration.

Both actions use `SectionSymmetry.ofKostant`, hence the group along the
section is its stabilizer and the action is by twisting. For a
$k'$-algebra $R$, `extendedAction` evaluates the parameter $d$ on the
disc with ring $(k_v\otimes_k R)[[t]]$. On the other side `oldTests`
forgets the $k'$-structure and extends scalars to $k_v$, giving the
base change of the original Weil-restricted action. A `Picard.ActionIso`
consists of natural isomorphisms of the group and space functors with
equivariance on every test algebra. The assertion asks for existence
and makes no canonical choice of these isomorphisms.
