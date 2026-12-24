# Character coordinates of idèle tensors

`TorusCoordinatesStatement` gives a concrete map for retaining the places
outside the three distinguished factors in the approximation argument for
Arthur, *A stable trace formula III*, §8, Lemma 8.1, pp. 118 and 122–123.
It is a derived fact about the tensor model. Arthur works with torus points.
In a splitting field the characters recover their multiplicative coordinates,
so restricting all character values gives a way of keeping the remaining
local data together.

Let $E/F$ be a Galois extension of number fields with finite group $G$ and
let $D$ be any integral representation of $G$. For an integral linear form
$\varphi$ on $D$, `contract` is the map $a\otimes d\mapsto\varphi(d)a$,
written for representations over any commutative ring. The form need not be
$G$-invariant. Given a finite set $W$ of finite places of $E$, `components`
restricts idèles to every infinite place and every place in $W$.
`coordinates` applies this restriction to the contraction of an element of
$(\mathbb A_E^\times\otimes D)^G$ by each $\varphi$. Its target
`CharacterValues` is a product indexed by the linear forms, with the product
topology. The additive notation in Lean represents multiplication of units.

The statement has three parts.

1. For each $d$, the coordinates of the group norm of $x\otimes d$ are
   continuous in the idèle $x$.
2. If $S$ contains all Galois conjugates of $W$, then `Supported S` holds.
   In other words, an idèle trivial at infinity and on $S$ gives zero
   coordinates after tensoring with $d$ and taking the group norm.
3. For any `FullPlace` outside $W$, the coordinates vanish on the image of
   invariant local tensors under `insertTensor` at that place.

These properties concern only the coordinate map. They do not identify
any particular torus or establish an identity of orbital integrals.
